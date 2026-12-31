import AMJoinCalendar
import AMInspectEnd

/-! All reads are statements about one joined program and one
joined execution. This includes both distinct readers of an output,
the added inspection and any provider reader retained at a cut. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue active byCut)
open _root_.W2.Mask (Backed Past exactRestriction)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {i j : Event p} {a b : Carrier z p}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "obs" => raw u.bytes h.cold p Issue.start
local notation "orig" => ordered (EveningC.SerialCut.program sch) R
local notation "G" => added z p R F
local notation "Z" => combined z p X F
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

open EveningC (Read readOf)
variable {Y : Execution (Carrier z p) Nat} {d : D} {value : Nat}

theorem full_iff (fixed0 : OnGraph z) (p : Posting v) (k : Nat) :
    (∀ e, Live z p k e) ↔ n ≤ k := by
  have main := fixed0.base.endpoint
  have dev := (main.schedule k).2.1.trans (main.schedule k).1
  constructor
  · exact fun all => dev.mp (fun e => all (.inl e))
  rintro le (e|x)
  · exact dev.mpr le e
  exact grows fixed0 le _ (checkedAtEnd z x)

theorem fullProgram (fixed0 : OnGraph z) (p : Posting v) (R : Event p → Event p → Prop)
    (F : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) (le : n ≤ k) :
    maskP (added z p R F) (Live z p k) = added z p R F ∧ maskX Y (Live z p k) = Y := by
  have yes := (full_iff fixed0 p k).mpr le
  simp only [_root_.W2.Mask.program,_root_.W2.Mask.execution,yes,ite_true,true_and,and_self]

variable (good : Whole z p R X F Y)
include good

theorem deviceRead {e f : z.source.g.E} (hit : Read z.source.g.p z.source.g.x e f value) :
    Read G Y (.inl e) (.inl f) value :=
  readOf good.valid hit.read ((good.physical f e).mpr hit.earlier)
    ((good.physicalData e).1.trans (congrArg Sum.inl hit.source))
    ((good.physicalData e).2.trans hit.loaded)

theorem atDevice {e f : z.source.g.E} (hit : Read z.source.g.p z.source.g.x e f value) (k : Nat) :
    Read (maskP G (Live z p k)) (maskX Y (Live z p k)) (.inl e) (.inl f) value ↔
      W2.Full.prefixAt z k e :=
  retained_iff (good.restriction k) (deviceRead good hit)

theorem checkRead (fixed0 : OnGraph z) (binds : Bound z p F)
    (run : Running z p R X) (x : Checks p) :
    Read G Y (.inr x) (.inl (F x)) (X.readValue x.val) := by
  have rd := checkReads u h.cold x
  have old := run.exactRun.full.reads x.val rd
  have rep : Match z p x.val (.inr x) := rfl
  obtain ⟨num,src⟩ := good.data x.val _ rep rd
  have left : Match z p (X.readsFrom x.val) (.inl (F x)) := boundSource binds run x
  refine readOf good.valid rfl ((good.logical _ _ _ _ left rep).mp ?_)
    ((identity fixed0 src left).mp rfl) num.symm
  rw [old.source]
  exact old.earlier

theorem atCheck (fixed0 : OnGraph z) (binds : Bound z p F)
    (run : Running z p R X) (x : Checks p) (t : Issue v → Nat) (k : Nat) :
    Read (maskP G (Live z p k)) (maskX Y (Live z p k)) (.inr x) (.inl (F x))
      (X.readValue x.val) ↔ byCut (raw u.bytes h.cold p t) k x.val :=
  (retained_iff (good.restriction k) (checkRead good fixed0 binds run x)).trans (checked t x k)

theorem atOutputs (fixed0 : OnGraph z) (x : Visit v d n) (f : CommVerify.DeepEP.Normal.F) :
    let host := DHost.sample (z.observers.host d) x.row f
    let dev := queueRead z x.row f
    let out := (z.source.m d).writer x.row (.output f)
    let value := x.word u (.output f)
    host ≠ dev ∧ ∀ k,
      let P := maskP G (Live z p k)
      let W := maskX Y (Live z p k)
      (Read P W (.inl host) (.inl out) value ↔ n ≤ k) ∧
      (Read P W (.inl dev) (.inl out) value ↔ n ≤ k) := by
  intro host dev out val
  obtain ⟨ne,queue,sample,_⟩ := queueNames z x.row f
  refine ⟨ne,?_⟩
  intro k P W
  have old := (mapped fixed0).sampling d x f
  have ok := fixed0.base.endpoint.data.timing.family.check k
  exact ⟨(atDevice good sample k).trans ((retained_iff ok sample).symm.trans (old.2.2 k).2.1),
    (atDevice good queue k).trans ((retained_iff ok queue).symm.trans (old.2.2 k).1)⟩

#assert_proof_axioms full_iff
#assert_proof_axioms fullProgram
#assert_proof_axioms deviceRead
#assert_proof_axioms atDevice
#assert_proof_axioms checkRead
#assert_proof_axioms atCheck
#assert_proof_axioms atOutputs
#print axioms atOutputs
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
