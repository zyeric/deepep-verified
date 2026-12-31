import AMShortcut

/-! A later deposit to the reused peer slot needs the previous consumer.
Hence no local predecessor of that deposit can intervene between its pull
and the deposit, even if the posting policy delays it. A local successor
of a take has to occur at a strictly later control tick. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
open CommVerify.DeepEP.Normal (F Use XWord)
open EveningC.SerialCut (program lt)
open _root_.W2.Stream (Event Posting Ended pull deposit take store emit)
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

theorem beforeDeposit (x : p.Written) (f : F) {z : Event p}
    (step : localOrder (program sch) z (deposit p x f)) :
    ((sch).time z).1 < 2*x.val.start := by
  have loc := step.2.1
  have earlier := step.1
  rcases z with a | b | c | d | g
  · cases loc
  · cases loc
  · rcases c with ⟨y,k⟩ | ⟨e,t⟩
    · have same : (y.val.owner,y.val.j%4,k) = (x.val.owner,x.val.j%4,f) :=
        Sum.inl.inj (Sum.inr.inj (Sum.inr.inj loc))
      have own := (Prod.mk.inj same).1
      have slot := (Prod.mk.inj (Prod.mk.inj same).2).1
      change lt (2*p.tick y.val,3) (2*p.tick x.val,3) at earlier
      simp only [lt] at earlier
      change 2*p.tick y.val < 2*x.val.start
      rcases Nat.lt_trichotomy y.val.j x.val.j with before|eq|after
      · obtain ⟨e,hit,prior0⟩ := y.val.recycle cold x.val own before slot
        have ready : p.tick y.val < e.last := by rw [← hit]; exact p.prior e
        omega
      · have := congrArg p.tick (y.val.key x.val own eq)
        omega
      have := p.ordered cold x y own.symm after slot.symm
      omega
    have same : (e.issue.owner,e.issue.j%4,t.field) = (x.val.owner,x.val.j%4,f) :=
      Sum.inl.inj (Sum.inr.inj (Sum.inr.inj loc))
    have own := (Prod.mk.inj same).1
    have slot := (Prod.mk.inj (Prod.mk.inj same).2).1
    change lt (2*e.last,0) (2*p.tick x.val,3) at earlier
    simp only [lt] at earlier
    change 2*e.last < 2*x.val.start
    have ready := p.prior e
    rcases Nat.lt_trichotomy e.issue.j x.val.j with before|eq|after
    · have := e.reuse x.val own before slot
      omega
    · have := congrArg p.tick (e.issue.key x.val own eq)
      omega
    have later : p.tick x.val < p.tick e.issue :=
      p.ordered cold x (p.done e) own.symm after slot.symm
    omega
  · cases loc
  cases loc

theorem afterTake (e : Ended v) (t : Use) {z : Event p}
    (step : localOrder (program sch) (take p e t) z) :
    2*e.last < ((sch).time z).1 := by
  have loc := step.2.1.symm
  have later := step.1
  have wr := read_left (P := program sch) (i := take p e t) rfl step
  rcases z with a | b | c | d | g
  · cases loc
  · cases loc
  · rcases c with ⟨x,f⟩ | q
    · have same : (x.val.owner,x.val.j%4,f) = (e.issue.owner,e.issue.j%4,t.field) :=
        Sum.inl.inj (Sum.inr.inj (Sum.inr.inj loc))
      have own := (Prod.mk.inj same).1
      have slot := (Prod.mk.inj (Prod.mk.inj same).2).1
      change lt (2*e.last,0) (2*p.tick x.val,3) at later
      simp only [lt] at later
      change 2*e.last < 2*p.tick x.val
      have ready := p.prior e
      rcases Nat.lt_trichotomy x.val.j e.issue.j with before|eq|after
      · have prior0 : p.tick x.val < p.tick e.issue :=
          p.ordered cold x (p.done e) own before slot
        omega
      · have := congrArg p.tick (x.val.key e.issue own eq)
        omega
      have := e.reuse x.val own.symm after slot.symm
      have lower := p.lower x.val x.property
      omega
    cases wr
  · cases loc
  cases loc

theorem toDeposit {i j : Event p} (d : Depends p i j) (x : p.Written) (f : F)
    (eq : j = deposit p x f) : i = pull p x.val f := by
  cases d with
  | post y g =>
    have same : (y,g) = (x,f) :=
      Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj eq)))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    rfl
  | _ => cases eq

theorem fromTake {i j : Event p} (d : Depends p i j) (e : Ended v) (t : Use)
    (eq : i = take p e t) :
    (∃ w : XWord, t = .x w ∧ j = store p e w) ∨ ∃ f : F, j = emit p e f := by
  cases d with
  | save q w =>
    have same := taken_eq p eq
    exact .inl ⟨w,same.2.symm,congrArg (fun z => store p z w) same.1⟩
  | operand q a f =>
    have same := taken_eq p eq
    exact .inr ⟨f,congrArg (fun z => emit p z f) same.1⟩
  | _ => cases eq

#assert_proof_axioms beforeDeposit
#assert_proof_axioms afterTake
#assert_proof_axioms toDeposit
#assert_proof_axioms fromTake
end Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
