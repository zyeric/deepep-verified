import BEpoch

/-! On the archived input all eight channel/domain/source columns cross
the ring. On each dense origin column take tickets 0, 4 and 8 together.
Both readers share the publication of ticket 0 and the receipt of 4. -/
namespace Q1.Progress.Native.Joint
open Routed (recorded)
variable {B : Launch} {v : Pair.Trace B} {c d : D} {s : S} {q N : Nat} {x : Stamp}

theorem Epoch.selected (e : Epoch B c (v.channel c) d s q N x) :
    Chosen v c x.issue ∧ Chosen v c x.apply ∧ Chosen v c x.read ∧
      Chosen v c x.pack ∧ Chosen v c x.lock ∧ Chosen v c x.mark := by
  obtain ⟨a,b,f,_⟩ := e.paid.bill.chosenAt
  exact ⟨a,b,f,e.installed.chosenAt⟩

variable {w : Pair.Trace recorded}

structure Routes (w : Pair.Trace recorded) (c : D) (x : Stamp) : Prop where
  same : ∃ t start lock release post arrive,
    Prior recorded c (w.channel c) 0 0 0 x.issue x.amount t start lock release post arrive ∧
    release < post ∧ post < arrive ∧ arrive < x.issue ∧
    (∃ b f e z k, Ballot (w.channel c) 0 0 7 0 x.amount x.issue post arrive b e z k ∧
      b < f ∧ f < e ∧ Copies (w.channel c) 0 7 0 f 0 ∧ Waits (w.channel c) 0 7 0 e 0 ∧
      Chosen w c f) ∧
    (∃ b e z k, Ballot (w.channel c) 0 0 0 0 x.amount x.issue post arrive b e z k ∧
      Skips (w.channel c) 0 0 0 e 0 ∧ Chosen w c e)

theorem Epoch.routes (e : Epoch recorded c (w.channel c) 0 0 4 N x) : Routes w c x := by
  obtain ⟨t,start,lock,release,post,arrive,_,a⟩ := e.previous (q' := 0) (by decide) rfl
  obtain ⟨rp,pl,lj⟩ := a.beforeIssue
  obtain ⟨b,f,z,k,take⟩ := a.rows 7
  obtain ⟨b',f',z',k',skip⟩ := a.rows 0
  have on := (a.identity.route 7).symm.trans (recordedMasks c).1
  have off := (a.identity.route 0).symm.trans (recordedMasks c).2
  obtain ⟨i,bi,ie,copy,wait⟩ := (take.record a.identity).2.2 on
  exact ⟨_,_,_,_,_,_,a,rp,pl,lj,
    ⟨b,i,f,z,k,take,bi,ie,copy,wait,take.chosenAt.2.2.2.2.2.2 i copy⟩,
    ⟨b',f',z',k',skip,(skip.record a.identity).2.1 off,skip.chosenAt.2.2.2.1⟩⟩

structure Recorded (w : Pair.Trace recorded) (N : Nat) : Prop extends End w N where
  every : ∀ c d s, ∃ x, Epoch recorded c (w.channel c) d s 4 N x
  dense : ∀ c, ∃ x y, Epoch recorded c (w.channel c) 0 0 4 N x ∧
    Epoch recorded c (w.channel c) 0 0 8 N y ∧ Routes w c x ∧
    x.mark < y.issue ∧ x.amount + 2 ≤ y.amount ∧
    x.amount < cache (w.channel c) 0 0 y.token (y.pack+1)

theorem recordedEnd (done : End w N) : Recorded w N := by
  have every (c d s) := (done.tickets c d s 4 (Routed.demands c d s).2).epoch (Nat.le_refl _)
  refine ⟨done,every,?_⟩
  intro c
  obtain ⟨x,hx⟩ := every c 0 0
  have lt : 8 < (recorded.slice c).total 0 0 := by
    rw [(Routed.demands c 0 0).1]
    rcases two c with h|h <;> subst c <;> decide +kernel
  obtain ⟨y,hy⟩ := (done.tickets c 0 0 8 lt).epoch (by decide)
  exact ⟨x,y,hx,hy,hx.routes,(hx.successive hy (by decide) rfl).2⟩

theorem archived (w : Pair.Trace recorded) (cold : w.state 0 = Pair.initial recorded) (fair : w.Fair) :
    Contract w ∧ Eventually (Recorded w) := by
  have ok := contract w cold fair
  obtain ⟨n,after⟩ := ok.finish
  exact ⟨ok,n,fun i ge => recordedEnd (after i ge)⟩

theorem exercised {p : List Choice} {z} (ran : Global recorded p z) :
    ∃ w : Pair.Trace recorded, Continuation recorded p z w ∧ Eventually (Recorded w) := by
  have out := continuation ran
  exact ⟨_,out,(archived _ out.properties.cold out.fair).2⟩

theorem recordedRun : ∃ w : Pair.Trace recorded, w.state 0 = Pair.initial recorded ∧ w.Fair ∧
    Contract w ∧ Eventually (Recorded w) := by
  obtain ⟨w,out,ok⟩ := exercised (p := []) (z := Pair.initial recorded) rfl
  exact ⟨w,out.properties.cold,out.fair,out.properties,ok⟩

#assert_proof_axioms Epoch.selected
#assert_proof_axioms Epoch.routes
#assert_proof_axioms recordedEnd
#assert_proof_axioms archived
#assert_proof_axioms exercised
#assert_proof_axioms recordedRun
end Q1.Progress.Native.Joint
