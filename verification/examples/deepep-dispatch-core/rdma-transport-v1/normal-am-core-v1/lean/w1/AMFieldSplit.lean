import AMFieldExact

/-! Separation from the former all-fields dependency relation. A real
replicated read still has a source even though it is not ordered into
the emit. The same index read is mandatory for the corresponding
weight and absent from the X computation in the least execution. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Consistent Execution)
open CommVerify.DeepEP.Normal (F Use XWord Lane)
open EveningC.SerialCut (program)
open EveningC (Read)
open _root_.W2.Stream (Event Posting Ended pack take stage store deposit emit fetch byCut receiver)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v : Pair.Trace B}

structure Probe (p : Posting v) (e : Ended v) (C : Event p → Event p → Prop) : Prop where
  stageUsed : C (stage p e 7) (emit p e (.x 7))
  stageOther : ¬ C (stage p e 8) (emit p e (.x 7))
  indirect : C (take p e (.x 7)) (emit p e (.x 7))
  missing : ¬ C (take p e (.idx 0)) (emit p e (.x 7))
  primary : C (take p e (.domain 0)) (emit p e .domain)
  replica : ¬ C (take p e (.domain 1)) (emit p e .domain)
  index : C (take p e (.idx 0)) (emit p e (.weight 0))
  weight : C (take p e (.weight 0)) (emit p e (.weight 0))
  crossField : C (pack p e.issue (.idx 0)) (fetch p e (.weight 0))
  independent : ¬ C (pack p e.issue (.idx 0)) (fetch p e (.x 7))

theorem probe {p : Posting v} {e : Ended v} {C : Event p → Event p → Prop}
    (sig : Signature p e C) : Probe p e C := by
  refine ⟨(sig.stage (.x 7) 7).mpr rfl,?_,(sig.take (.x 7) (.x 7)).mpr (.inr ⟨7,rfl,rfl⟩),?_,
    (sig.take .domain (.domain 0)).mpr (.inl rfl),?_,
    (sig.take (.weight 0) (.idx 0)).mpr (.inl (.inl rfl)),
    (sig.take (.weight 0) (.weight 0)).mpr (.inl (.inr rfl)),
    (sig.pack (.weight 0) (.idx 0)).mpr (.inr ⟨0,rfl,rfl⟩),?_⟩
  · intro on0
    have eq := (sig.stage (.x 7) 8).mp on0
    exact (by decide : (7 : XWord) ≠ 8) (F.x.inj eq)
  · intro on0
    rcases (sig.take (.x 7) (.idx 0)).mp on0 with bad|⟨_,_,bad⟩
    · exact bad
    cases bad
  · intro on0
    rcases (sig.take .domain (.domain 1)).mp on0 with bad|⟨_,bad,_⟩
    · change Use.domain 1 = Use.domain 0 at bad
      exact (by decide : (1 : CommVerify.DeepEP.Normal.Lane) ≠ 0) (Use.domain.inj bad)
    cases bad
  intro on0
  rcases (sig.pack (.x 7) (.idx 0)).mp on0 with bad|⟨_,bad,_⟩ <;> cases bad

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) {X : Execution (Event p) Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "base" => ordered (program sch) (steps u cold p)
local notation "old" => ordered (program sch) (links u cold p)
local notation "ref" => least sch (steps u cold p)

theorem relax (ok : Consistent old X) : Consistent base X :=
  weaken (P := old) (R := steps u cold p) (inLinks u cold p) ok

theorem relaxCut (k : Nat) (ok : Consistent (maskP old (byCut sch k)) X) :
    Consistent (maskP base (byCut sch k)) X :=
  weaken (P := maskP old (byCut sch k)) (R := restricted (steps u cold p) (byCut sch k))
    (fun i j h => ⟨h.1,h.2.1,inLinks u cold p i j h.2.2⟩) ok

structure AtCut (e : Ended v) (k : Nat) : Prop where
  valid : Consistent (maskP base (byCut sch k)) (maskX ref (byCut sch k))
  snapshot : Result u p (maskP base (byCut sch k)) (maskX ref (byCut sch k)) e (.x 7)
  replica : Read (maskP base (byCut sch k)) (maskX ref (byCut sch k))
    (take p e (.domain 1)) (deposit p (p.done e) .domain) (e.issue.word u.bytes .domain)
  other : Read (maskP base (byCut sch k)) (maskX ref (byCut sch k))
    (stage p e 8) (store p e 8) (e.issue.word u.bytes (.x 8))
  actual : Probe p e (maskX ref (byCut sch k)).cause
  forced : Signature p e (Forced p (maskP base (byCut sch k)))
  rejected : ¬ Consistent (maskP old (byCut sch k)) (maskX ref (byCut sch k))
  overstrong : ¬ Path u p (maskP base (byCut sch k)) (maskX ref (byCut sch k)) e (.idx 0) 7 (.x 7)

theorem atCut (e : Ended v) {k : Nat} (done : e.last < k) : AtCut u cold p e k := by
  have ok := (canonical u cold p).1.cuts k
  obtain ⟨rd,out⟩ := finite u cold p ok
  have read := receiver (n := k) u.bytes cold p e (.domain 1) 8 (.x 7)
  have tests := probe (exactActual u cold p e done)
  refine ⟨ok,out e done (.x 7),rd _ (read.1.mpr done),rd _ (read.2.2.1.mpr done),
    tests,exactCut u cold p e done,?_,fun h => tests.missing h.arg⟩
  intro stronger
  have top := (outputLive u cold p e done (.x 7)).1
  have dep := Depends.operand (p := p) e (.idx 0) (.x 7)
  exact tests.missing (stronger.programOrderCausal ⟨depsInside u cold p dep top,top,.inr dep⟩)

structure Separation (e : Ended v) : Prop where
  valid : LocalRun u cold (steps u cold p) ref
  selected : Results u cold p (steps u cold p) ref
  family : FamilyAt u cold (steps u cold p) ref
  actual : Probe p e (ref).cause
  forced : Signature p e (Forced p base)
  formerly : links u cold p (take p e (.idx 0)) (emit p e (.x 7))
  omitted : ¬ steps u cold p (take p e (.idx 0)) (emit p e (.x 7))
  rejected : ¬ Consistent old ref
  overstrong : ¬ Paths u cold (steps u cold p) ref
  cuts : ∀ k, e.last < k → AtCut u cold p e k

theorem separate (e : Ended v) : Separation u cold p e := by
  obtain ⟨good,data,family,_⟩ := canonical u cold p
  have tests := probe (exactLeast u cold p e)
  have dep : links u cold p (take p e (.idx 0)) (emit p e (.x 7)) :=
    .inr (.operand e (.idx 0) (.x 7))
  exact ⟨good,data,family,tests,exactFull u cold p e,dep,
    fun h => tests.missing (good.valid.programOrderCausal h),
    fun ok => tests.missing (ok.programOrderCausal dep),
    fun h => tests.missing (h (e.last+1) e (Nat.lt_succ_self _) (.idx 0) 7 (.x 7)).arg.2.2,
    fun _ done => atCut u cold p e done⟩

#assert_proof_axioms probe
#assert_proof_axioms relax
#assert_proof_axioms relaxCut
#assert_proof_axioms atCut
#assert_proof_axioms separate
#print axioms separate
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
