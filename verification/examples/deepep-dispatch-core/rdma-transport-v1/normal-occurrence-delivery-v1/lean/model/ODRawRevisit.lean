import ODRFAck

/-! The caller's own raw choice is bounded by a state at a strictly
earlier visit. The first read is free. No hypothesis names an eventual
answer, a read source, a cause edge, a completed run, or another graph. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (AtRead monotone)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}
    {c : D} {w : Word} {l : L} {p i t : Nat}

def RawRevisit (v : Pair.Trace B) : Prop :=
  ∀ c w l i t, i < t → AtRead (v.channel c) i w l → AtRead (v.channel c) t w l →
    ∀ x, ((v.channel c).offer t).sample l = some x →
      w.value ((v.channel c).cut i) ≤ x

theorem RawRevisit.bound (h : RawRevisit v) (lt : i < t)
    (first : AtRead (v.channel c) i w l) (next : AtRead (v.channel c) t w l) :
    w.value ((v.channel c).cut i) ≤ (v.channel c).values t w l := by
  have up := Q1.Progress.Evening.monotone (v.channel c) w (Nat.le_of_lt lt)
  rw [Q1.Progress.Evening.Interval.value next,Q1.Progress.Evening.Interval.clip]
  refine Nat.le_min.mpr ⟨up,?_⟩
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  cases raw : ((v.channel c).offer t).sample l with
  | none => exact up
  | some x => exact h c w l i t lt first next x raw

/-- A read reaching the value of a strict positive publication is
causally downstream of that publication in the given stream. -/
theorem Stream.causeOfCovered (s : Stream v X) (ask : AtRead (v.channel c) i w l)
    (le : p ≤ i) (pos : 0 < p) (wr : Written v (.put c w p))
    (cover : w.value ((v.channel c).cut p) ≤ (v.channel c).values i w l) :
    X.cause (.put c w p) (.get c w i l) := by
  obtain ⟨d,src,_,edge⟩ := s.version (c := c) ask
  have reach : p ≤ d := Nat.le_of_not_gt fun behind =>
    Nat.not_lt_of_ge (Nat.le_trans cover (Nat.le_of_eq src.value.symm)) (wr.2 d behind)
  rcases Nat.lt_or_eq_of_le reach with lt | rfl
  · have ok := s.cuts (i+1)
    have a : Pulse.Writes v (i+1) (.put c w p) := writeAt.mpr ⟨Nat.le_succ_of_le le,wr⟩
    have b : Pulse.Writes v (i+1) (.put c w d) :=
      ⟨Nat.le_succ_of_le src.earlier,fun x hx => Nat.lt_of_lt_of_eq (src.first x hx) src.value.symm⟩
    have into : (part v X (i+1)).cause (.put c w d) (.get c w i l) :=
      ⟨⟨Nat.le_succ_of_le src.earlier,.inl b⟩,
        ⟨Nat.le_refl _,.inr ⟨Nat.lt_succ_self _,ask⟩⟩,edge⟩
    exact (ok.causeTrans (issued ok a b rfl pos lt) into).2.2
  exact edge

theorem orderOfRevisit (s : Stream v X) (h : RawRevisit v) : RFOrder v X := by
  intro c w l i t j k le first next left right
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · obtain ⟨a,old,oa,_⟩ := s.version (c := c) first
    obtain ⟨b,new,nb,_⟩ := s.version (c := c) next
    have ja : j = a := congrArg Pulse.clock (left.symm.trans oa)
    have kb : k = b := congrArg Pulse.clock (right.symm.trans nb)
    rw [ja,kb]
    apply Nat.le_of_not_gt
    intro rev
    have bound := h.bound (c := c) lt first next
    have low := Q1.Progress.Evening.monotone (v.channel c) w old.earlier
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq old.value.symm)
      (Nat.le_trans low (Nat.le_trans bound (Nat.le_of_eq new.value.symm)))) (old.first b rev)
  exact Nat.le_of_eq (congrArg Pulse.clock (left.symm.trans right))

theorem ackOfRevisit (s : Stream v X) (h : RawRevisit v) : OneAck v X := by
  intro c w l often p pos wr
  obtain ⟨i,pi,first⟩ := often p
  obtain ⟨t,it,next⟩ := often (i+1)
  have le := Nat.le_trans pi (Nat.le_of_lt it)
  exact ⟨t,le,next,s.causeOfCovered (c := c) next le pos wr
    (Nat.le_trans (Q1.Progress.Evening.monotone (v.channel c) w pi)
      (h.bound (c := c) it first next))⟩

theorem refreshOfRevisit (s : Stream v X) (h : RawRevisit v) : Refresh v X := by
  intro c w l often i j p pi jp wr first _
  obtain ⟨t,it,next⟩ := often (i+1)
  refine ⟨t,Nat.le_of_lt it,next,?_⟩
  intro stuck
  obtain ⟨k,src,rf,_⟩ := s.version (c := c) next
  have eq : k = j := congrArg Pulse.clock (rf.symm.trans stuck)
  have cover := Nat.le_trans (Q1.Progress.Evening.monotone (v.channel c) w pi)
    (h.bound (c := c) it first next)
  exact Nat.not_lt_of_ge (Nat.le_trans cover (Nat.le_of_eq src.value.symm))
    (wr.2 k (Nat.lt_of_le_of_lt (Nat.le_of_eq eq) jp))

#assert_proof_axioms RawRevisit
#assert_proof_axioms RawRevisit.bound
#assert_proof_axioms Stream.causeOfCovered
#assert_proof_axioms orderOfRevisit
#assert_proof_axioms ackOfRevisit
#assert_proof_axioms refreshOfRevisit
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
