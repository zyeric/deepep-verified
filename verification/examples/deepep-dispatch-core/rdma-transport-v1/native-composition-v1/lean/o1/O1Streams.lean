import O1Credit

/-! Match input identities and bit fields before relating two histories.
No packet list, merged order, token at an output position or row is
assumed. The cut is relevant only on actual input positions. -/
namespace Q1.Progress.Output.Bridge
open CommVerify.DeepEP.Normal
open CommVerify.DeepEP.Normal.Chain (Packet)
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
variable {B : Launch} {d c : D} {s : S} {a : Safe.Plan} {q t : Nat}

structure InputMatch (B : Launch) (d : D) (a : Safe.Plan) : Prop where
  lengths : ∀ s, a.n s = B.length s
  split : ∀ s t, t < B.length s → (t < a.cut s ↔ t < B.cut s)
  mask : ∀ s t, t < B.length s → Nvl.Pack.mask (a.src s t) = (B.mask s d t).val

def packets (B : Launch) (d c : D) (s : S) :=
  let u := B.slice c
  (u.tokens d s).map (fun x => (⟨u.first s+x,u.flags s d x⟩ : Packet))

private theorem placement (B : Launch) (s : S) (c : D) (t : Nat) :
    ((B.slice c).first s ≤ t ∧ t - (B.slice c).first s < (B.slice c).count s) ↔
      t < B.length s ∧ Safe.side (B.cut s) t = c := by
  rcases two c with eq|eq <;> subst c <;> simp [Launch.slice,Launch.split,Safe.side] <;>
    omega

theorem packetMem (B : Launch) (d c : D) (s : S) (p : Packet) :
    p ∈ packets B d c s ↔ p.token < B.length s ∧ Safe.side (B.cut s) p.token = c ∧
      (B.mask s d p.token).val = p.mask ∧ p.mask ≠ 0 := by
  unfold packets
  dsimp only
  rw [List.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨lt,ne⟩ := ((B.slice c).mem d s x).mp h
    obtain ⟨bound,whereAt⟩ := (placement B s c ((B.slice c).first s+x)).mp
      ⟨Nat.le_add_right _ _,by simpa using lt⟩
    exact ⟨bound,whereAt,rfl,ne⟩
  · rintro ⟨lt,whereAt,value,ne⟩
    obtain ⟨le,hi⟩ := (placement B s c p.token).mpr ⟨lt,whereAt⟩
    let x := p.token - (B.slice c).first s
    have same : (B.slice c).first s+x = p.token := Nat.add_sub_of_le le
    have flag : (B.slice c).flags s d x = p.mask := by
      rw [Input.flags,same]
      exact value
    exact ⟨x,((B.slice c).mem _ _ _).mpr ⟨hi,flag.symm ▸ ne⟩,by rw [same,flag]⟩

namespace InputMatch
variable (h : InputMatch B d a)
include h

theorem selects (r) : Selects B d a r := by
  intro s t
  have flag (lt : t < B.length s) :
      (B.mask s d t).val.testBit r.val = true ↔ a.src s t (1536+r.val) = 1 := by
    rw [← h.mask _ _ lt]
    exact (Nvl.Pack.flags (a.legal s t (by rw [h.lengths]; exact lt))).2 r
  rw [wants,Safe.Plan.wants,h.lengths]
  exact and_congr_right flag

theorem streams (c : D) (s : S) : (a.chan c).p s = packets B d c s := by
  have mem (p : Packet) : p ∈ (a.chan c).p s ↔ p ∈ packets B d c s := by
    rw [a.packet,packetMem,h.lengths]
    apply and_congr_right
    intro lt
    have side : Safe.side (a.cut s) p.token = Safe.side (B.cut s) p.token := by
      simp only [Safe.side,h.split _ _ lt]
    rw [side,h.mask _ _ lt]
  let beforePacket := fun p q : Packet => p.token < q.token
  have left : ((a.chan c).p s).Pairwise beforePacket := by
    rw [a.streams,Safe.packets,List.pairwise_map]
    exact List.pairwise_lt_range.filter _
  have right : (packets B d c s).Pairwise beforePacket := by
    unfold packets
    dsimp only
    rw [List.pairwise_map]
    exact ((B.slice c).ordered d s).imp (fun lt => Nat.add_lt_add_left lt _)
  have distinct {p q : Packet} (lt : beforePacket p q) : p ≠ q :=
    fun eq => Nat.ne_of_lt lt (congrArg Packet.token eq)
  have perm := (List.perm_ext_iff_of_nodup (left.imp distinct) (right.imp distinct)).mpr mem
  exact perm.eq_of_pairwise (fun _ _ _ _ x y => (Nat.lt_asymm x y).elim) left right

theorem atTicket (mem : t ∈ (B.slice c).tokens d s)
    (index : (B.slice c).ticket d s t = q) :
    ((a.chan c).p s)[q]? = some ⟨(B.slice c).first s+t,(B.slice c).flags s d t⟩ := by
  rw [h.streams,packets]
  rw [List.getElem?_map,← index,List.getElem?_eq_getElem ((B.slice c).ticket_lt mem),
    (B.slice c).lookup mem]
  rfl
end InputMatch

#assert_proof_axioms InputMatch.atTicket
#assert_proof_axioms InputMatch.selects
end Q1.Progress.Output.Bridge
