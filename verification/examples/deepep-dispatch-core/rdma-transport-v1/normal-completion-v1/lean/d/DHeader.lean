import DLayoutPlan

/-! Recover the launch metadata from a supplied Safe.Plan and InputMatch.
This removes the need for projecting the producer's header implementation
or asking for an extra prefix correctness witness. -/
namespace Q1.Progress.Output.Dispatch.Header
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000
variable {B : Launch} {d : D} {p : Safe.Plan} (supply : Bridge.InputMatch B d p)
include supply

theorem width (c : D) (r : R) (s : S) :
    ((p.q c r).targets s).length = (B.slice c).rowCount d r s := by
  have walk := (p.valid c).route r
  have left := (p.check c r).route.order s
  have right : (Chain.selected (p.chan c).p r s).Pairwise (· < ·) := by
    have eq : (p.chan c).p = Bridge.packets B d c := funext (supply.streams c)
    rw [eq,Chain.selected,Bridge.packets,List.pairwise_map]
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact ((B.slice c).ordered d s).imp (fun lt => Nat.add_lt_add_left lt _)
  have perm := (List.perm_ext_iff_of_nodup (left.imp (fun lt => Nat.ne_of_lt lt))
    (right.imp (fun lt => Nat.ne_of_lt lt))).mpr (fun t => (walk.target s t).symm)
  rw [perm.length_eq,Chain.selected,supply.streams]
  simp [Bridge.packets,List.filter_map,Function.comp_def,Input.rowCount]

theorem spans (r : R) (s : S) :
    Q.Prefix.decode ((p.pref 0 r).finish s) = (B.slice 0).rowCount d r s ∧
    Q.Prefix.decode ((p.pref 1 r).finish s) = (sourceKeys B d r s).length := by
  have step (c : D) :
      Q.Prefix.decode ((p.pref c r).finish s) =
        Q.Prefix.decode ((p.pref c r).start s) + (B.slice c).rowCount d r s := by
    rw [← width supply c]
    exact ((Q.Record.prefixOK ((p.valid c).route r).sample.1) s).2.2
  have zero := step 0
  rw [((p.starts r).2.2 s).1] at zero
  have first : Q.Prefix.decode ((p.pref 0 r).finish s) = (B.slice 0).rowCount d r s :=
    zero.trans (Nat.zero_add _)
  refine ⟨first,?_⟩
  rw [step 1,← ((p.starts r).2.2 s).2.1,first,DLayout.countSource]

theorem canonical : DLayout.Channels B d p.chan := by
  refine ⟨fun c => funext (supply.streams c),p.valid,?_,?_⟩
  · intro c r s
    have one : (p.pref 0 r).rankBase s =
        if s = 0 then 0 else (sourceKeys B d r 0).length := by
      rcases two s with rfl|rfl
      · exact (p.starts r).1
      · exact (p.starts r).2.1.trans (spans supply r 0).2
    rcases two c with rfl|rfl
    · exact one
    · exact ((p.starts r).2.2 s).2.2.symm.trans one
  · intro c r s
    change (p.pref c r).start s = _
    rcases two c with rfl|rfl
    · exact ((p.starts r).2.2 s).1.trans (B.adjacent d r s).2.2.1.symm
    · have lo : (p.pref 0 r).finish s ≤ (p.pref 0 r).start s :=
        ((Q.Record.prefixOK ((p.valid 0).route r).sample.1) s).1.2.1
      rw [((p.starts r).2.2 s).1] at lo
      have decoding := (spans supply r s).1
      unfold Q.Prefix.decode at decoding
      rw [← ((p.starts r).2.2 s).2.1]
      change (p.pref 0 r).finish s = Input.encode ((B.slice 0).rowCount d r s)
      rw [← decoding,Input.encode,Int.toNat_of_nonneg (by omega)]
      omega

#assert_proof_axioms canonical
#print axioms canonical
end Q1.Progress.Output.Dispatch.Header
