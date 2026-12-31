import Reference
import ReceiverExample

/-! Non-vacuity, geometry and guards. An ordinal witness for the
module, not a trace recovered from accelerator measurements. -/
namespace N9.Reference.Examples
open CommVerify.EventGraph CommVerify.Completion
open N9.ReceiverLanes N9.ReceiverClosure N9.ReceiverClosure.Example

def ports : Ports where
  node a := 10*a+10
  before := Nat.lt
  trans := Nat.lt_trans
  strict := Nat.lt_irrefl

def group (q : Nat) : Store where
  job := ⟨⟨0,q,0,packed q 0,576,none⟩,true,.written (some q)⟩
  mode := .full
  waiter := 0
  pendingGroups := 0
  exit := 200000*q+5765

def incoming (q : Nat) : Crossing := ⟨200000*q+6098,true,0,0,528⟩

def outbound : Forward program obs demo ports where
  ok := ok
  layout := layout
  projects := by
    intro i j h
    change 10*i+10 < 10*j+10 at h
    change i < j
    omega
  ctl := control
  store := group
  bound := by intros; simp [Store.bound,group]
  waitRule := by intro q _ _; exact ⟨some q,rfl⟩
  exportAt := by
    intro q _ _ b
    change 10*(20000*q+b.val)+10 < 200000*q+5765
    omega
  signals := by
    intro q used s w a large
    have sw := (write_iff s).mp w
    have addr : slot s = (1,0) := a.trans (pollAt q 0).2
    have idx : pos s = 576 := by
      simp only [slot,key,ite_eq_left sw.2] at addr
      split at addr <;> simp_all
    simp only [program,value,idx,ite_true] at large
    refine ⟨idx,?_⟩
    have e := decompose s
    rw [idx] at e
    unfold idAt at e
    change 200000*q+5765 < 10*s+10
    omega
  enter := incoming
  fence := by intros; exact ⟨rfl,rfl,rfl⟩
  toFence := by intro q _; change 10*(20000*q+577+0)+10 < 200000*q+6098; omega
  toIssue := by intro q _; change 200000*q+6098 < 10*(20000*q+609)+10; omega
  importAt := by
    intro q _ _ _ b _
    change 10*(20000*q+609)+10 < 10*(20000*q+(620+568*0+b.val))+10
    omega

-- The head projection reuses the control-word pattern in a separate
-- address space. Poll j sees head j-2 for j >= 3.
def select (j : Nat) : Option Nat :=
  if j < 3 then none else some ((ticket (j-3)).poll 0)

def leave (w : Nat) : Crossing := ⟨200000*(gen w+1)-40,true,0,0,528⟩
def nextStore (j : Nat) : Crossing := ⟨200000*j+5,true,0,0,576⟩

def returned : Reverse program obs demo ports where
  pre q := 200000*q+6095
  lead := by intro q _; change 10*(20000*q+577+0)+10 < 200000*q+6095; omega
  rendezvous := by
    intro q _ l b _ _
    change 200000*q+6095 < 10*(20000*q+(620+568*l.val+b.val))+10
    omega
  endWarp q := 200000*q+190000
  ordinary := by
    intro q _ l b _ _
    change 10*(20000*q+(620+568*l.val+b.val))+10 < 200000*q+190000
    omega
  tx q := 200000*q+188000
  waitAt q := 200000*q+189000
  phase q := q
  capture := by
    intro q _ b _
    change 10*(20000*q+(620+568*0+b.val))+10 < 200000*q+188000
    omega
  success := by intros; simp [ports]
  loop := by intro q _; change 200000*q+190000 < 200000*(q+1)+190000; omega
  head := program
  sample := obs
  legal := ok
  base j := j
  selected := select
  member := by intros; omega
  room := by
    intro j _
    unfold select
    split
    · simp; omega
    · simp only [Option.map_some,Option.getD_some,(pollAt (j-3) 0).1] <;> omega
  ret s := 200000*(gen s+1)-30
  got a := 200000*(gen a+1)-20
  leave := leave
  admit := nextStore
  origin := by
    intro j issued a sel _
    unfold select at sel
    split at sel
    · contradiction
    obtain rfl := Option.some.inj sel
    have live : j-3 < 12 := by change j < 12 at issued; omega
    have c := control (j-3) live
    have rd := c.pollRead 0
    have same := (atRead ((read_iff _).mp rd)).2.2.2
    have g : gen (obs.readsFrom ((ticket (j-3)).poll 0)) = j-3 :=
      same.trans (id_gen _ (by decide))
    have value := (ok.valueAgreement rd).symm.trans (pollAt (j-3) 0).1
    have sig := (mapping outbound (q:=j-3) live).published
      _ (ok.rfIsWrite rd) (ok.rfSameAddress rd) (by rw [value]; exact Nat.lt_succ_self _)
    refine ⟨rd,c.acquire 0,c.scope 0,sig.1,?_,⟨rfl,rfl,rfl⟩,?_,?_⟩
    · rw [value]; exact live
    · simp [ports,value,leave,g] <;> omega
    · simp [ports,leave,g] <;> omega
  liftSync := by
    intro a rd _ _
    have g : gen (obs.readsFrom a) = gen a := (atRead ((read_iff _).mp rd)).2.2.2
    simp [ports,g] <;> omega
  enter := by
    intro j _ a sel
    refine ⟨⟨rfl,rfl,rfl⟩,?_⟩
    unfold select at sel
    split at sel
    · contradiction
    obtain rfl := Option.some.inj sel
    have g : gen ((ticket (j-3)).poll 0) = j-3 := id_gen _ (by decide)
    simp [ports,nextStore,g] <;> omega
  overwrite := by
    intro j _ _ b
    change 200000*j+5 < 10*(20000*j+b.val)+10
    omega

theorem allTwelve : ∀ q, q < 12 → Correct obs demo q := strengthened outbound returned

theorem pairWitness : ∀ q, q < 12 → Correct obs demo q := by
  apply pair outbound _ _ creditValid
  · intro i j used issued l b a
    exact exampleRealized.response i used l b a j issued (widen b)
  · intro i used
    apply route ok (control i used)
    intro _ l _
    change i < obs.readValue ((ticket i).poll l)
    rw [(pollAt i l).1]
    omega
  · intro i j wrap used b eq
    have live : i < demo.t.limit := Nat.lt_trans (show i < j by omega)
      (Nat.lt_of_lt_of_le used layout.length)
    obtain ⟨wi,_,ai,_⟩ := layout.writer i live (widen b)
    obtain ⟨wj,_,aj,_⟩ := layout.writer j (Nat.lt_of_lt_of_le used layout.length) (widen b)
    refine ⟨(write_iff _).mp wi,(write_iff _).mp wj,ai.trans ((congrArg (Prod.mk demo.buffer) eq).trans aj.symm),?_⟩
    change 20000*i+b.val < 20000*j+b.val
    omega

#assert_proof_axioms allTwelve
#assert_proof_axioms pairWitness
end N9.Reference.Examples
