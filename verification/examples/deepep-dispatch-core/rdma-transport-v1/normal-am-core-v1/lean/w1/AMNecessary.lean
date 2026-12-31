import AMFairCases

/-! Deletion minimality in the named family only. The schedule and
sample duties must hold for the same eligible work item. Varying the
retained duties never changes the customer's query or launch. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Seven
open Independent (B fits good starved stale hole split)
open Q1.Progress.Evening (Provider)
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Posting Event)
set_option maxRecDepth 65536
set_option maxHeartbeats 13500000

variable {v : Pair.Trace B}

inductive Duty where
  | attempt | sample | span | vote

def Spans (v : Pair.Trace B) :=
  ∀ i c w l x, Middle v i c w l x → ∃ b e, e < i ∧ Span v c w (clipped v i c w x) b e

def Require (keep : Duty → Prop) (v : Pair.Trace B) :=
  (∀ n, (∃ c k, Enabled v n c k) → ∃ c k, Enabled v n c k ∧
    (keep .attempt → (v.channel c).Schedules k) ∧
    (keep .sample → Demand (v.channel c) k)) ∧
  (keep .span → Spans v) ∧ (keep .vote → Independent.Votes v)

theorem spans_iff (cold : v.state 0 = Pair.initial B) :
    Spans v ↔ Independent.Origins v := by
  constructor
  · intro covered i c w l x j h
    have p : Middle v i c w l x :=
      ⟨h.1,Nat.lt_of_le_of_lt (Nat.zero_le _) h.2.2.2.1,
        Nat.lt_of_lt_of_le h.2.2.2.2
          (Q1.Progress.Evening.monotone (v.channel c) w (Nat.succ_le_of_lt h.2.1))⟩
    obtain ⟨_,e,lt,span⟩ := covered i c w l x p
    exact (Q1.Progress.Evening.Interval.absent_iff (Native.coldChannel v cold c) i w l).mpr
      ⟨j,h.skipped⟩ ⟨e,Nat.le_of_lt lt,span.stop.trans h.1.value.symm⟩
  intro origins i c w l x p
  have backed := (Independent.origins_iff cold).mp origins (i+1)
  exact spanOfMiddle cold p (backed c i (Nat.lt_succ_self _) w l p.1.ask)

theorem requiredBySuccess (cold : v.state 0 = Pair.initial B)
    (ok : ∃ m, Success Independent.payload fits v m) (keep : Duty → Prop) : Require keep v := by
  obtain ⟨one,all⟩ := (success_iff Independent.payload fits cold).mpr ok
  obtain ⟨origins,votes⟩ := (Independent.legal_iff v).mp ((guards_iff cold).mp all)
  refine ⟨?_,fun _ => (spans_iff cold).mpr origins,fun _ => votes⟩
  intro n choices
  obtain ⟨c,k,on,site,read⟩ := one n choices
  exact ⟨c,k,on,fun _ => site,fun _ => read⟩

theorem sufficient (cold : v.state 0 = Pair.initial B)
    {keep : Duty → Prop} (all : ∀ duty, keep duty) :
    Require keep v ↔ ∃ m, Success Independent.payload fits v m := by
  refine ⟨?_,fun ok => requiredBySuccess cold ok keep⟩
  rintro ⟨choose,span,vote⟩
  apply (success_iff Independent.payload fits cold).mp
  refine ⟨?_,?_⟩
  · intro n choices
    obtain ⟨c,k,on,site,read⟩ := choose n choices
    exact ⟨c,k,on,site (all .attempt),read (all .sample)⟩
  exact fun i c _ _ => ⟨span (all .span) i c,vote (all .vote) i c⟩

theorem samples (late : SettledSamples v) (c : D) (k : Work) :
    Demand (v.channel c) k := by
  have seen := Extra.Local.latest (visibleOfNoStale late.noStale c)
  have read := seen.needs k
  cases k with
  | issue d s => exact fun r => Extra.Window.restrict (seen.columns d s r)
  | _ => exact read

theorem attempts (service : RetryService v) (c : D) (k : Work) :
    (v.channel c).Schedules k :=
  fun site _ => service.each c site.kind site rfl

/-- The failed local obligations are distinct on the two plateaus.
No scheduling requirement is imposed on a site merely because it was
offered. Some eligible work must lack the indicated support. -/
theorem localFailures :
    (∃ n, ∀ i, n ≤ i →
      (∃ k, Enabled starved i 1 k) ∧
      ∀ c k, Enabled starved i c k → ¬ (starved.channel c).Schedules k) ∧
    (∃ n, ∀ i, n ≤ i →
      (∃ k, Enabled stale i 1 k) ∧
      ∀ c k, Enabled stale i c k → ¬ Demand (stale.channel c) k) := by
  obtain ⟨n,h⟩ := pendingBoth.1.jam
  obtain ⟨m,g⟩ := pendingBoth.2.jam
  exact ⟨⟨n,fun i le => ⟨(h i le).1,fun c k on sched =>
      (h i le).2 c k on ⟨sched,samples (Overlooked.settled B) c k⟩⟩⟩,
    ⟨m,fun i le => ⟨(g i le).1,fun c k on read =>
      (g i le).2 c k on ⟨attempts Independent.stillServed c k,read⟩⟩⟩⟩

theorem omission (keep : Duty → Prop) (j : Duty) (drop : ¬ keep j) :
    ∃ v : Pair.Trace B, v.state 0 = Pair.initial B ∧ Require keep v ∧ Denied v ∧
      (Pending v ∨ ∃ i, Rejected v i) := by
  cases j with
  | attempt =>
    obtain ⟨cold,_,settled,origin,votes,_⟩ := Independent.table.serviceOnly
    refine ⟨starved,cold,⟨?_,fun _ => (spans_iff cold).mpr origin,fun _ => votes⟩,
      pendingBoth.1.denied,.inl pendingBoth.1⟩
    rintro n ⟨c,k,on⟩
    exact ⟨c,k,on,fun held => False.elim (drop held),fun _ => samples settled c k⟩
  | sample =>
    obtain ⟨cold,service,_,origin,votes,_⟩ := Independent.table.visibilityOnly
    refine ⟨stale,cold,⟨?_,fun _ => (spans_iff cold).mpr origin,fun _ => votes⟩,
      pendingBoth.2.denied,.inl pendingBoth.2⟩
    rintro n ⟨c,k,on⟩
    exact ⟨c,k,on,fun _ => attempts service c k,fun held => False.elim (drop held)⟩
  | span =>
    obtain ⟨cold,service,settled,_,votes,_⟩ := Independent.table.originOnly
    refine ⟨hole,cold,⟨?_,fun held => False.elim (drop held),fun _ => votes⟩,
      rejectedBoth.1.denied,.inr ⟨18,rejectedBoth.1⟩⟩
    rintro n ⟨c,k,on⟩
    exact ⟨c,k,on,fun _ => attempts service c k,fun _ => samples settled c k⟩
  | vote =>
    obtain ⟨cold,service,settled,origin,_⟩ := Independent.table.voteOnly
    refine ⟨split,cold,⟨?_,fun _ => (spans_iff cold).mpr origin,fun held => False.elim (drop held)⟩,
      rejectedBoth.2.denied,.inr ⟨22,rejectedBoth.2⟩⟩
    rintro n ⟨c,k,on⟩
    exact ⟨c,k,on,fun _ => attempts service c k,fun _ => samples settled c k⟩

theorem minimal (keep : Duty → Prop) :
    (∀ v : Pair.Trace B, v.state 0 = Pair.initial B →
      Require keep v → ∃ m, Success Independent.payload fits v m) ↔ ∀ j, keep j := by
  constructor
  · intro rule j
    apply Classical.byContradiction
    intro drop
    obtain ⟨v,cold,ok,no,_⟩ := omission keep j drop
    exact no.1 (rule v cold ok)
  exact fun all _ cold => (sufficient cold all).mp

/-- Hold one z fixed on the first successful cut. Any single X
delivering the Exact interface at all cuts has the same table as z. -/
theorem populated :
    (∀ keep, Require keep good) ∧
    ∃ m, ∃ h : Provider good m, ∃ first : First good m,
      let z := W2.Rise.model Independent.payload fits h first.1
      Success Independent.payload fits good m ∧ Endpoint z ∧ CompleteTable good m ∧
      (∀ fuel, m ≤ fuel → Online.packed good fuel = (m,.accepted)) ∧
      ∀ p : Posting good, ∀ X : Execution (Event p) Nat, Observed X → Cell X = Visible z := by
  obtain ⟨cold,_,_,_,_,fair,legal,_⟩ := Independent.table.positive
  have win := (success_iff Independent.payload fits cold).mp
    ⟨oneReadyOfFair fair,(guards_iff cold).mpr legal⟩
  refine ⟨requiredBySuccess cold win,?_⟩
  obtain ⟨m,ok⟩ := win
  have keep := ok
  obtain ⟨h,first,main,_⟩ := ok
  refine ⟨m,h,first,keep,main,complete cold first.1,
    fun fuel le => (main.schedule fuel).1.mpr le,?_⟩
  intro p X seen
  funext k d r s t j f a
  exact propext (((seen k).1 d r s t j f a).trans ((main.data.computed k).1 d r s t j f a).symm)

#assert_proof_axioms spans_iff
#assert_proof_axioms requiredBySuccess
#assert_proof_axioms sufficient
#assert_proof_axioms samples
#assert_proof_axioms attempts
#assert_proof_axioms localFailures
#assert_proof_axioms omission
#assert_proof_axioms minimal
#assert_proof_axioms populated
#print axioms minimal
#print axioms populated
end Q1.Progress.Output.Dispatch.Late.Night.AM.Seven
