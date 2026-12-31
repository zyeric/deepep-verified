import AMInspectEndProbe

/-! Exactly characterize the endpoints of the additional decision
edges using a logged inspection. No extra ordering is inferred for
an execution that did not request these edges. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open EveningC.Reuse (Access)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {d c : D} {s : S} {r : R} {j i : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v}
open CommVerify.EventGraph (Execution)
open Native.Joint (Token Readout)
variable {cold : v.state 0 = Pair.initial B}
    {rel : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "ck" => checkMask p d c s r j i
local notation "bit" => Nat.testBit (Execution.readValue X ck) (Fin.val r)
open _root_.W2.Stream (load)
open EveningC.Reuse.Projection (Op)

theorem decisionCases {x y : Event p} :
    Decision p n x y ↔ ∃ d, ∃ a : Visit v d n,
      (probe a p).val = x ∧ ∃ f, y = load p a.issue f := by
  constructor
  · intro edge
    cases edge with
    | copy a f => exact ⟨_,a,rfl,f,rfl⟩
  rintro ⟨_,a,rfl,f,rfl⟩
  exact .copy a f

theorem probePlace {d' : D} {a : Visit v d' n} (eq : (probe a p).val = ck) : d' = d := by
  have name : (d',Op.get a.row.item.point.channel a.row.item.source a.row.r
      a.row.item.ticket .metadata a.clock.inspect .mask) =
      (d,Op.get c s r j .metadata i .mask) := Sum.inl.inj eq
  exact (Prod.mk.inj name).1

theorem decisionAt (act : Access (v.channel c) d s r j .metadata i) (y : Event p) :
    Decision p n ck y ↔ ∃ a : Visit v d n,
      EveningC.Identifies a.row c s r j ∧ ∃ f, y = load p a.issue f := by
  rw [decisionCases]
  constructor
  · rintro ⟨d',a,eq,rest⟩
    have same : d' = d := probePlace (a := a) (p := p) eq
    subst d'
    exact ⟨a,(identifiedProbe p act a).mpr eq,rest⟩
  rintro ⟨a,id,rest⟩
  exact ⟨d,a,(identifiedProbe p act a).mp id,rest⟩

theorem decisionBit (run : LocalRun u cold rel X) (done : v.Finished n)
    (act : Access (v.channel c) d s r j .metadata i) :
    bit = true ↔ ∃ y, Decision p n ck y := by
  rw [probeBit run done act]
  constructor
  · rintro ⟨a,eq⟩
    exact ⟨load p a.issue .mask,decisionCases.mpr ⟨d,a,eq,.mask,rfl⟩⟩
  rintro ⟨y,edge⟩
  obtain ⟨a,id,_⟩ := (decisionAt act y).mp edge
  exact ⟨a,(identifiedProbe p act a).mp id⟩

theorem noDecisionBit (run : LocalRun u cold rel X) (done : v.Finished n)
    (act : Access (v.channel c) d s r j .metadata i) :
    bit = false ↔ ∀ y, ¬ Decision p n ck y := by
  constructor
  · intro off y edge
    exact Bool.false_ne_true (off.symm.trans ((decisionBit run done act).mpr ⟨y,edge⟩))
  intro none
  cases eq : bit with
  | false => rfl
  | true =>
    obtain ⟨y,edge⟩ := (decisionBit run done act).mp eq
    exact (none y edge).elim

#assert_proof_axioms decisionCases
#assert_proof_axioms probePlace
#assert_proof_axioms decisionAt
#assert_proof_axioms decisionBit
#assert_proof_axioms noDecisionBit
#print axioms decisionBit
#print axioms noDecisionBit
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
