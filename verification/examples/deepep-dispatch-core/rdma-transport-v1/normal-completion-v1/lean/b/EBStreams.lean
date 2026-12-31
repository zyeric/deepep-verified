import EBSpec

/-! Packet identity before a plan exists. No stream, selected order,
scatter or channel template is required in addition to Payload. -/
namespace Q1.Progress.Output.Evening.Payload
open CommVerify.DeepEP.Normal
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
variable {B : Launch} {d : D}

theorem streams (x : Payload B d) (c s : D) :
    Bridge.packets B d c s = Safe.packets x.src B.length B.cut c s := by
  have mem (p : Chain.Packet) :
      p ∈ Safe.packets x.src B.length B.cut c s ↔ p ∈ Bridge.packets B d c s := by
    rw [Bridge.packetMem]
    simp only [Safe.packets,List.mem_map,List.mem_filter,List.mem_range,Bool.and_eq_true,
      decide_eq_true_eq,bne_iff_ne]
    constructor
    · rintro ⟨t,⟨lt,whereAt,on⟩,rfl⟩
      exact ⟨lt,whereAt,(x.mask s t lt).symm,on⟩
    · rintro ⟨lt,whereAt,eq,on⟩
      have same := (x.mask s p.token lt).trans eq
      exact ⟨p.token,⟨lt,whereAt,by rw [same];exact on⟩,by rw [same]⟩
  let lt := fun p q : Chain.Packet => p.token < q.token
  have l : (Safe.packets x.src B.length B.cut c s).Pairwise lt := by
    rw [Safe.packets,List.pairwise_map]
    exact List.pairwise_lt_range.filter _
  have h : (Bridge.packets B d c s).Pairwise lt := by
    unfold Bridge.packets
    dsimp only
    rw [List.pairwise_map]
    exact ((B.slice c).ordered d s).imp (fun u => Nat.add_lt_add_left u _)
  have unique {p q : Chain.Packet} (o : lt p q) : p ≠ q :=
    fun eq => Nat.ne_of_lt o (congrArg Chain.Packet.token eq)
  have perm := (List.perm_ext_iff_of_nodup (l.imp unique) (h.imp unique)).mpr mem
  exact (perm.eq_of_pairwise (fun _ _ _ _ a b => (Nat.lt_asymm a b).elim) l h).symm

#assert_proof_axioms streams
#print axioms streams
end Q1.Progress.Output.Evening.Payload
