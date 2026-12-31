import ODMissCounter

/-! No RFOrder hypothesis. Coupling the same graph to actual samples
suffices to turn a finite miss budget into all three tail properties. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (AtRead monotone)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}

theorem retire_iff (s : Stream v X) :
    RetireSources v X ↔ Bounded v := by
  refine ⟨fun old => (bounded_iff v).mpr (old.visible s),?_⟩
  intro bd c w l j p older posted
  obtain ⟨cap,pays⟩ := bd c w l
  obtain ⟨n,clear⟩ := drains pays
  refine ⟨max n p,?_⟩
  intro i late ask rf
  obtain ⟨k,born,src,_⟩ := s.version (c := c) ask
  have eq : k = j := congrArg Pulse.clock (src.symm.trans rf)
  subst k
  have before := posted.2 j older
  have bad := Nat.lt_of_lt_of_le before
    (monotone (v.channel c) w (Nat.le_trans (Nat.le_max_right _ _) late))
  apply clear i (Nat.le_trans (Nat.le_max_left _ _) late)
  refine (event_iff _ _ _ _).mpr ⟨ask,?_⟩
  intro latest
  exact Nat.ne_of_lt bad (born.value.trans latest)

theorem service (s : Stream v X) (bd : Bounded v) :
    RetireSources v X ∧ Arrivals v X ∧ OneAck v X ∧ Refresh v X := by
  have gone := (retire_iff s).mpr bd
  have reach : Arrivals v X := by
    intro c w l _ p pos posted
    obtain ⟨n,tail⟩ := gone.past c w l p posted
    refine ⟨n,?_⟩
    intro i ge ask
    obtain ⟨d,born,rf,edge⟩ := s.version (c := c) ask
    have le := tail i ge ask d rf
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · have ok := s.cuts (i+1)
      have dd : Pulse.Writes v (i+1) (.put c w d) :=
        ⟨Nat.le_succ_of_le born.earlier,fun x hx =>
          Nat.lt_of_lt_of_eq (born.first x hx) born.value.symm⟩
      have pp : Pulse.Writes v (i+1) (.put c w p) := writeAt.mpr
        ⟨Nat.le_trans (Nat.le_of_lt lt) dd.1,posted⟩
      have into : (part v X (i+1)).cause (.put c w d) (.get c w i l) :=
        ⟨⟨dd.1,.inl dd⟩,⟨Nat.le_refl _,.inr ⟨Nat.lt_succ_self _,ask⟩⟩,edge⟩
      exact (ok.causeTrans (issued ok pp dd rfl pos lt) into).2.2
    exact edge
  refine ⟨gone,reach,?_,?_⟩
  · intro c w l often p pos posted
    obtain ⟨n,tail⟩ := reach c w l often p pos posted
    obtain ⟨i,late,ask⟩ := often (max n p)
    exact ⟨i,by omega,ask,tail i (by omega) ask⟩
  intro c w l often i j p _ old posted _ _
  obtain ⟨n,tail⟩ := gone c w l j p old posted
  obtain ⟨t,late,ask⟩ := often (max n i)
  exact ⟨t,by omega,ask,tail t (by omega) ask⟩

#assert_proof_axioms retire_iff
#assert_proof_axioms service
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
