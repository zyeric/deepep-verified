import ParamLocal
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Chain
open CommVerify.EventGraph

abbrev Reader := Fin 8
abbrev Pos := D × Nat

structure Packet where
  token : Nat
  mask : Nat
  deriving DecidableEq, Inhabited

abbrev Streams := D → List Packet
def get (p : Streams) (s : D) (i : Nat) := ((p s)[i]?).getD default
def takes (p : Streams) (r : Reader) (x : Pos) := (get p x.1 x.2).mask.testBit r.val
def selected (p : Streams) (r : Reader) (s : D) :=
  ((p s).filter (fun a => a.mask.testBit r.val)).map Packet.token

-- All intervals are half-open. upper is the RDMA offer, tail the
-- cumulative number of NVL hits published by this scan.
structure Batch where
  s : D
  lo : Nat
  hi : Nat
  upper : Nat
  reused : Bool
  tail : Nat
  deriving DecidableEq, Inhabited

namespace Batch
def span (b : Batch) := (List.range' b.lo (b.hi-b.lo)).map (fun i => (b.s,i))
def sent (p : Streams) (r : Reader) (b : Batch) := b.span.filter (takes p r)

theorem visit {b : Batch} {s : D} {i : Nat} :
    (s,i) ∈ b.span ↔ b.s=s ∧ b.lo≤i ∧ i<b.hi := by
  simp [span,List.mem_range']
  constructor
  · rintro ⟨⟨j,a,e⟩,same⟩;exact ⟨same,by omega,by omega⟩
  · rintro ⟨same,lo,hi⟩;exact ⟨⟨i-b.lo,by omega,by omega⟩,same⟩

def legal (p : Streams) (r : Reader) (chunk old : Nat) (b : Batch) :=
  let n := (sent p r b).length
  b.lo < b.hi ∧ b.hi ≤ b.upper ∧ b.upper ≤ (p b.s).length ∧
  n ≤ chunk ∧ b.tail = old+n ∧
  (b.hi < b.upper → n=chunk) ∧
  (n=chunk → takes p r (b.s,b.hi-1) = true)

instance (p : Streams) (r : Reader) (chunk old : Nat) (b : Batch) :
    Decidable (legal p r chunk old b) := by unfold legal;dsimp only;infer_instance

-- Reaching the chunk size stops at its final hit. A full scan may
-- end in any number of misses below that threshold.
theorem minimal {p : Streams} {r : Reader} {chunk old : Nat} {b : Batch}
    (ok : legal p r chunk old b) (i : Nat) (inside : i < b.hi) :
    ((sent p r b).filter (fun x => decide (x.2 < i))).length < chunk := by
  have le := List.length_filter_le (fun x => decide (x.2 < i)) (sent p r b)
  obtain ⟨lo,_,_,bound,_,_,last⟩ := ok
  by_cases full : (sent p r b).length=chunk
  · have mem : (b.s,b.hi-1) ∈ sent p r b :=
      List.mem_filter.mpr ⟨visit.mpr ⟨rfl,by omega,by omega⟩,last full⟩
    have lt : ((sent p r b).filter (fun x => decide (x.2 < i))).length < (sent p r b).length := List.length_filter_lt_length_iff_exists.mpr
      (show ∃ x ∈ sent p r b, ¬decide (x.2 < i) = true from
        ⟨_,mem,by simp;omega⟩)
    omega
  omega
end Batch

abbrev Log := List Batch
def examined (xs : Log) : List Pos := xs.flatMap Batch.span
def hits (p : Streams) (r : Reader) (xs : Log) := (examined xs).filter (takes p r)

-- A domain's cached offer survives visits to the other domain.
def track (s : D) (n : Nat) : Nat → Nat → Log → Bool
  | head,_,[] => head == n
  | head,upper,b::bs =>
    if b.s = s then
      (b.lo == head && (b.reused == decide (head < upper)) &&
       (!b.reused || b.upper == upper)) && track s n b.hi b.upper bs
    else track s n head upper bs

def spans (p : Streams) (r : Reader) (chunk : Nat) : Nat → Log → Bool
  | _,[] => true
  | old,b::bs => decide (Batch.legal p r chunk old b) && spans p r chunk b.tail bs

theorem progress {p : Streams} {r : Reader} {chunk old : Nat} {xs : Log}
    (ok : spans p r chunk old xs = true) (b : Batch) (mem : b ∈ xs) :
    ∃ prev, Batch.legal p r chunk prev b := by
  induction xs generalizing old with
  | nil => contradiction
  | cons a xs ih =>
    simp only [spans,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases List.mem_cons.mp mem with e|e
    · subst b;exact ⟨_,ok.1⟩
    · exact ih ok.2 e

theorem projection (s : D) (b : Batch) :
    Merge.project s b.span = if b.s=s then List.range' b.lo (b.hi-b.lo) else [] := by
  unfold Merge.project Batch.span
  rw [List.filter_map]
  by_cases same : b.s=s <;> simp [same,Function.comp_def]

theorem coverage {p : Streams} {r : Reader} {chunk old : Nat} {xs : Log}
    (ok : spans p r chunk old xs = true) (s : D) (head upper : Nat)
    (tr : track s (p s).length head upper xs = true) :
    head ≤ (p s).length ∧ Merge.project s (examined xs) =
        List.range' head ((p s).length-head) := by
  induction xs generalizing old head upper with
  | nil => simp [track] at tr;subst head;simp [Merge.project,examined]
  | cons b bs ih =>
    simp only [spans,Bool.and_eq_true,decide_eq_true_eq] at ok
    have app : Merge.project s (examined (b::bs)) =
        Merge.project s b.span ++ Merge.project s (examined bs) := by
      simp [Merge.project,examined,List.filter_append]
    rw [app,projection]
    by_cases same : b.s=s
    · simp [track,same] at tr
      obtain ⟨lo,cached⟩ := tr
      obtain ⟨le,eq⟩ := ih ok.2 _ _ cached
      have e : b.lo=head := lo.1.1
      have := ok.1.1
      rw [ite_eq_left same,eq,e]
      refine ⟨by omega,?_⟩
      rw [show (p s).length-head = (b.hi-head)+((p s).length-b.hi) by omega,← List.range'_append]
      simp only [Nat.one_mul,show head+(b.hi-head)=b.hi by omega]
    · simp [track,same] at tr
      simpa [same] using ih ok.2 _ _ tr

#assert_proof_axioms coverage
#assert_proof_axioms Batch.minimal
end CommVerify.DeepEP.Normal.Chain
