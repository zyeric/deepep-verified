import LWDetected
import W2Tape
import W2Bridge

/-! A prefix has a logical record even if it is rejected at this or
a later tick. The stream schedule is distinct from the completed graph.
No fairness, completion, strict test or future witness is needed here. -/
namespace Q1.Progress.Output.Dispatch.Late.PrefixData
open CommVerify.DeepEP.Normal
open CommVerify.EventGraph (Consistent Execution)
open _root_.W2.Stream
open EveningC.SerialCut (program execution)
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 49152
set_option maxHeartbeats 6500000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B)

def Logical (p : Posting v) :=
  let s := _root_.W2.Stream.trace u.bytes cold p
  _root_.W2.Mask.Family (_root_.W2.Mask.program (program s) (active s))
    (_root_.W2.Mask.execution (execution s) (active s)) (date s) (byCut s) ∧
  (∀ n, Consistent (prefixAt u.bytes cold p n) (history u.bytes cold p n)) ∧
  (∀ m n, m ≤ n →
    _root_.W2.Mask.program (prefixAt u.bytes cold p n) (byCut s m) = prefixAt u.bytes cold p m ∧
    _root_.W2.Mask.execution (history u.bytes cold p n) (byCut s m) = history u.bytes cold p m) ∧
  (∀ m n, m ≤ n → ∀ fact0, _root_.W2.Stream.recorded u.bytes cold p m fact0 → _root_.W2.Stream.recorded u.bytes cold p n fact0) ∧
  (∀ n, ∀ X : Execution (Event p) Nat, Consistent (prefixAt u.bytes cold p n) X →
    ∀ i, (prefixAt u.bytes cold p n).access i = .read →
      X.readsFrom i = s.fromWrite i ∧ X.readValue i = s.value (s.fromWrite i))

theorem logical (p : Posting v) : Logical u cold p := by
  obtain ⟨family,valid,nested⟩ := _root_.W2.Stream.allCuts u.bytes cold p
  refine ⟨family,valid,nested,?_,?_⟩
  · rintro m n le _ ⟨i,live,same⟩
    exact ⟨i,family.grows m n le i live,same⟩
  intro n X ok i read
  have h := _root_.W2.Stream.forced ok read
  exact ⟨h.source,h.loaded⟩

def Records :=
  ∀ n, ∀ mode : Mode,
    _root_.W2.Stream.Tape.fromList u.bytes mode (Native.tape v.offer n) =
      _root_.W2.Stream.recorded u.bytes cold (mode.policy v) n ∧
    (∀ w : Pair.Trace B, ∀ eq : Viability.PairedSame v w n,
      _root_.W2.Stream.recorded u.bytes cold (mode.policy v) n =
        _root_.W2.Stream.recorded u.bytes (eq.1.symm.trans cold) (mode.policy w) n) ∧
    ((Q1.Progress.Evening.Monitor.AllWords.run B (Native.tape v.offer n)).strict = none ↔
      Provider v n)

theorem records : Records u cold := by
  intro n mode
  obtain ⟨atHere,strict⟩ := _root_.W2.Stream.Tape.atActual cold n u.bytes mode
  exact ⟨atHere,fun _ eq => _root_.W2.Stream.localOnly eq cold u.bytes mode,strict⟩

variable (fit : ∀ d, Output.Evening.Fits B d)

/-- Equality holds for every earlier projection, not only the final record.
The continuation is fixed before quantifying the posting policy. -/
def Preserving (n : Nat) :=
  ∃ w : Pair.Trace B, ∃ start : w.state 0 = Pair.initial B,
    Viability.PairedSame v w n ∧ Permanent u fit w ∧
    ∀ k, k ≤ n → ∀ mode : Mode,
      _root_.W2.Stream.recorded u.bytes cold (mode.policy v) k = _root_.W2.Stream.recorded u.bytes start (mode.policy w) k ∧
      _root_.W2.Stream.Tape.fromList u.bytes mode (Native.tape v.offer k) =
        _root_.W2.Stream.recorded u.bytes start (mode.policy w) k

theorem preserving_iff (n : Nat) : Preserving u cold fit n ↔ Provider v n := by
  have test := (records u cold n .immediate).2.2
  constructor
  · rintro ⟨w,init,same,valid,_⟩
    apply test.mp
    apply (continuation u fit _).mpr
    rw [Native.tape_length]
    refine ⟨w,?_,permanent_iff.mpr valid⟩
    unfold Native.tape
    apply List.map_congr_left
    intro i hi
    exact (same.2 i (List.mem_range.mp hi)).symm
  intro h
  obtain ⟨w,tape,ok⟩ := (continuation u fit _).mp (test.mpr h)
  have start := (necessary ok).1
  rw [Native.tape_length] at tape
  have kept : Viability.PairedSame v w n := by
    refine ⟨cold.trans start.symm,?_⟩
    intro i lt
    exact Option.some.inj ((_root_.W2.Stream.Tape.offers v n i lt).symm.trans
      ((congrArg (fun xs : List Choice => xs[i]?) tape.symm).trans
        (_root_.W2.Stream.Tape.offers w n i lt)))
  refine ⟨w,start,kept,permanent_iff.mp ok,?_⟩
  intro k le mode
  have shorter : Viability.PairedSame v w k :=
    ⟨kept.1,fun i lt => kept.2 i (Nat.lt_of_lt_of_le lt le)⟩
  have same := (records u cold k mode).2.1 w shorter
  exact ⟨same,(records u cold k mode).1.trans same⟩

#assert_proof_axioms logical
#assert_proof_axioms records
#assert_proof_axioms preserving_iff
#print axioms preserving_iff
end Q1.Progress.Output.Dispatch.Late.PrefixData
