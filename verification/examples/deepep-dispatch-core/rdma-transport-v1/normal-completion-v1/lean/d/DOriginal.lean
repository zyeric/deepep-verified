import DConsume
import DTwoHosts

/-! Consume the producer's own Safe.Execution even if unused channel
split metadata is represented differently. Only the Packing index is
transported, with equality of both data fields; the full Joint, clock,
read values and external event graph are unchanged. -/
namespace Q1.Progress.Output.Dispatch.Original
open CommVerify.DeepEP.Normal
open Reference (Parts)
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

variable {a : Chain.Channel} {h : a.Valid} {c : D} {p q : a.Packing}
private theorem packEq (value : p.value = q.value) (input : p.input = q.input) : p = q := by
  cases p
  cases q
  simp only at value input
  subst_vars
  rfl

def changePack (eq : p = q) (j : a.Joint h c p) : a.Joint h c q :=
  eq ▸ j

theorem keep (eq : p = q) (j : a.Joint h c p) :
    HEq (changePack eq j) j ∧ (changePack eq j).flow.c = j.flow.c ∧
      (changePack eq j).e = j.e := by
  cases eq
  exact ⟨HEq.rfl,rfl,rfl⟩

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
  (z : Consumer.Both v n u)

theorem packing (d c : D) : (z d).plan.packed c = (Consumer.plan z d).packed c := by
  apply packEq
  · funext s i
    change Chain.packed s ((z d).plan.src s _) ((z d).plan.pad c s i) =
      Chain.packed s ((u.bytes d).src s _) ((Consumer.plan z d).pad c s i)
    rw [(z d).src,Provided.packed (z d)] <;> rfl
  · change Chain.sender (z d).plan.src (z d).plan.lo (z d).plan.experts =
      Chain.sender (u.bytes d).src (u.bytes d).lo (u.bytes d).experts
    rw [(z d).src,(z d).lo,(z d).experts] <;> rfl

abbrev Programs := ∀ d, Safe.Execution (z d).plan

variable (run : Programs z)
def parts : Parts (Consumer.plan z) :=
  fun d c => changePack (packing z d c) ((run d).run c)

def Calls := ∀ d c, ((run d).run c).flow.c = (z d).clock c
def Standard := ∀ d c r e, Q.access e ≠ .read → (((run d).run c).e r).readsFrom e = e

theorem anchored (bound : Calls z run) : Consumer.Anchored z (parts z run) :=
  fun d c => (keep (packing z d c) ((run d).run c)).2.1.trans (bound d c)

theorem normalized (usual : Standard z run) : Parts.Normalized (parts z run) := by
  intro d c r e other
  have same := congrFun (keep (packing z d c) ((run d).run c)).2.2 r
  exact (congrArg (fun ex => ex.readsFrom e) same).trans (usual d c r e other)

variable (rings : Consumer.Rings z) (usual : Standard z run) (bound : Calls z run)
def projected := Consumer.attach rings (normalized z run usual) (anchored z run bound)

theorem identical (d c : D) : HEq (((projected z run rings usual bound).runs d).run c)
    ((run d).run c) :=
  (heq_of_eq (Consumer.preserved rings (normalized z run usual)
    (anchored z run bound) d c)).trans (keep (packing z d c) ((run d).run c)).1

theorem withHost (cut : Cut v n) (tr : Streams v) :
    let before := projected z run rings usual bound
    let after := DeviceView.both cut before
    (∀ d c, HEq ((after.runs d).run c) ((run d).run c)) ∧
    after.Conclusion (DeviceView.observers cut before) tr := by
  refine ⟨?_,(DeviceView.readback cut _ tr).2⟩
  intro d c
  exact (heq_of_eq (congrArg (fun e => e.run c) (DeviceView.unchanged cut (projected z run rings usual bound) d))).trans
    (identical z run rings usual bound d c)

#assert_proof_axioms keep
#assert_proof_axioms packing
#assert_proof_axioms identical
#assert_proof_axioms withHost
#print axioms withHost
end Q1.Progress.Output.Dispatch.Original
