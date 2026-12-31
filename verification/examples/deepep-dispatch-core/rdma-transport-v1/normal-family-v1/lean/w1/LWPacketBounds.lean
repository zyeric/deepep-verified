import LWParameters

/-!
Every packet addressed to a domain has at least one bit in that
domain's eight-reader mask. Summing the readers' selected row counts
therefore bounds RDMA packet counts even on a highly sparse launch.
These are arithmetic results for the model. They do not bound original
token numbers, elapsed ticks or allocation addresses.
-/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000

namespace PacketCount

private def total (f : R → Nat) : List R → Nat
  | [] => 0
  | r :: rs => f r + total f rs

private theorem mono {f g : R → Nat} (le : ∀ r, f r ≤ g r) (rs : List R) :
    total f rs ≤ total g rs := by
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons r rs ih => exact Nat.add_le_add (le r) ih

private theorem strict {f g : R → Nat} (le : ∀ r, f r ≤ g r)
    {r : R} (lt : f r < g r) {rs : List R} (mem : r ∈ rs) :
    total f rs < total g rs := by
  induction rs with
  | nil => contradiction
  | cons i xs ih =>
    rw [total,total]
    rcases List.mem_cons.mp mem with eq | tail
    · subst i
      have rest := mono le xs
      omega
    · have first := le i
      have rest := ih tail
      omega

private theorem add (f g : R → Nat) (rs : List R) :
    total f rs + total g rs = total (fun r => f r + g r) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [total]
    omega

private theorem limit {f : R → Nat} {n : Nat} (h : ∀ r, f r ≤ n) (rs : List R) :
    total f rs ≤ n * rs.length := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    rw [total,List.length_cons,Nat.mul_succ]
    have step := h r
    omega

private theorem hit : ∀ m : Fin 256, m.val ≠ 0 → ∃ r : R, m.val.testBit r.val = true := by
  decide +kernel

private def marks (xs : List Chain.Packet) (r : R) : Nat :=
  (xs.filter (fun p => p.mask.testBit r.val)).length

private theorem cover (xs : List Chain.Packet)
    (ok : ∀ p, p ∈ xs → p.mask < 256 ∧ p.mask ≠ 0) :
    xs.length ≤ total (marks xs) (List.finRange 8) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons p xs ih =>
    have before := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    obtain ⟨small,nz⟩ := ok p (by simp)
    obtain ⟨r,on⟩ := hit ⟨p.mask,small⟩ nz
    have bit : p.mask.testBit r.val = true := on
    have more : marks xs r < marks (p :: xs) r := by simp [marks,bit]
    have grow (t : R) : marks xs t ≤ marks (p :: xs) t := by
      unfold marks
      rw [List.filter_cons]
      split
      · rw [List.length_cons]
        exact Nat.le_succ _
      · exact Nat.le_refl _
    have mem : r ∈ List.finRange 8 := by simp
    exact Nat.lt_of_le_of_lt before (strict grow more mem)

private theorem column (B : Launch) (c d : D) (s : S) :
    (B.slice c).total d s ≤ total (fun r => (B.slice c).rowCount d r s) (List.finRange 8) := by
  have eq : marks (Bridge.packets B d c s) = fun r => (B.slice c).rowCount d r s := by
    funext r
    have h := Output.Evening.Layout.count (B := B) (d := d) (r := r) (c := c) s
    rw [Chain.selected,List.length_map] at h
    exact h
  have good (p : Chain.Packet) (mem : p ∈ Bridge.packets B d c s) :
      p.mask < 256 ∧ p.mask ≠ 0 := by
    rw [Bridge.packetMem] at mem
    obtain ⟨_,_,flag,nz⟩ := mem
    exact ⟨flag ▸ (B.mask s d p.token).isLt,nz⟩
  have bound := cover _ good
  rw [eq,Port.count] at bound
  exact bound

def arrivals (B : Launch) (d : D) : Nat :=
  ((B.slice 0).total d 0 + (B.slice 0).total d 1) +
  ((B.slice 1).total d 0 + (B.slice 1).total d 1)

theorem bound {B : Launch} (h : Within B) (d : D) : arrivals B d ≤ 357913936 := by
  have channel (c : D) :
      (B.slice c).total d 0 + (B.slice c).total d 1 ≤
        total ((B.slice c).rows d) (List.finRange 8) := by
    have le := Nat.add_le_add (column B c d 0) (column B c d 1)
    rw [add] at le
    have rows : (B.slice c).rows d = fun r =>
        (B.slice c).rowCount d r 0 + (B.slice c).rowCount d r 1 := by
      funext r
      rw [Input.rows_eq]
    rw [rows]
    exact le
  have le := Nat.add_le_add (channel 0) (channel 1)
  rw [add] at le
  have high := limit (f := fun r => (B.slice 0).rows d r + (B.slice 1).rows d r)
    (n := 44739242) (h d) (List.finRange 8)
  have exactSize : 44739242 * (List.finRange 8).length = 357913936 := by decide +kernel
  exact Nat.le_trans le (Nat.le_trans high (Nat.le_of_eq exactSize))

end PacketCount

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D} {r : R} {e : Item}

theorem Within.upstream (h : Within B) (d : D) (s : S) :
    (B.slice 0).total d s + (B.slice 1).total d s ≤ 357913936 := by
  have high := PacketCount.bound h d
  unfold PacketCount.arrivals at high
  rcases two s with rfl | rfl <;> omega

theorem Within.rdma (h : Within B) (c d : D) (r : R) (s : S) :
    -(2^31 : Int) < (B.words c d r s).rdmaEnd ∧
    (B.words c d r s).rdmaEnd ≤ (B.words c d r s).rdmaStart ∧
    (B.words c d r s).rdmaStart < 0 ∧
    N9.ForwarderBatch.decodePrefix (B.words c d r s).rdmaEnd =
      N9.ForwarderBatch.decodePrefix (B.words c d r s).rdmaStart + (B.slice c).total d s := by
  have high := h.upstream d s
  rcases two c with rfl | rfl <;>
    simp [Launch.words,Input.encode,N9.ForwarderBatch.decodePrefix] <;> omega

/-- Bounds on an actual item at any prefix. No finish premise is used. -/
theorem Within.item (h : Within B) (x : Actual v d r n e) :
    e.ticket < 357913936 ∧ e.point.index < 44739242 ∧ e.row B d r < 44739242 := by
  have input := (B.slice e.point.channel).ticket_lt x.member
  rw [x.locate] at input
  have high := h.upstream d e.source
  let run := v.channel e.point.channel
  have row := (run.sound n).endp d r
  have pub : posted run d r n ≤ (B.slice e.point.channel).rows d r :=
    Nat.le_trans (Nat.le_of_eq row.equal.symm) row.bounds.limit.2.2
  have inside : e.point.index < (B.slice e.point.channel).rows d r :=
    Nat.lt_of_lt_of_le x.consumed (Nat.le_trans (observed run d r n) pub)
  have small := h d r
  refine ⟨?_,?_,Nat.lt_of_lt_of_le x.address ((DLayout.fits_iff B d r).mp (h.fits d r))⟩
  · rcases two e.point.channel with eq | eq <;> rw [eq] at input <;> omega
  · rcases two e.point.channel with eq | eq <;> rw [eq] at inside <;> omega

#assert_proof_axioms PacketCount.bound
#assert_proof_axioms Within.upstream
#assert_proof_axioms Within.rdma
#assert_proof_axioms Within.item
#print axioms PacketCount.bound
#print axioms Within.rdma
#print axioms Within.item
end Q1.Progress.Output.Dispatch.Late
