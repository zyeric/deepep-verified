import DAccount
import EAMonitorFullProvider
import EBMirror
import ECByTicket

/-! Joint consumer of the three frozen evening exports. The monitor
is evaluated on the given tape, the mirror on the graph's own projected
run, and ticket queries on the actual cell provider. They must agree
on a single row. No fresh schedule is selected by this customer. -/
namespace Q1.Progress.Output.Dispatch.Entrance.Supplied
open CommVerify.DeepEP.Normal
open Q1.Progress.Evening.Monitor.AllWords
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
    (q : Supplied u fit h done)

def Match {d : D} (x : Direct.Row v d n) :=
  let b := channels u h done fit d
  let a := (q.source.provider d).binding
  let z := q.placed.view (rings u h done fit)
  q.Account d x.r (x.item.key B).1 (x.item.key B).2 ∧
    (∃ j, b.Agree a (q.placed.run d) x j ∧
      ∀ i, b.Agree a (q.placed.run d) x i → i = j) ∧
    ∃ i w k, Through z q.observers (q.source.m d) x i w k
      (q.source.write d x) (q.source.read d x)

theorem matchRow {d : D} (x : Direct.Row v d n) : q.Match x := by
  have rs := q.checked.1
  let b := channels u h done fit d
  have clock := fun c => (rs.projection d c).2.1
  exact ⟨((q.byKey d x.r (x.item.key B).1 (x.item.key B).2).1).mp x.actual.eligible,
    b.compareAt (q.source.provider d).binding (q.placed.run d) clock x,rs.through.each d x⟩

def Public : Prop :=
  (atTime v n).strict = none ∧
  (∀ c i, i < n → ∀ w lane, Q1.Progress.Evening.AtRead (v.channel c) i w lane →
    ∃ j, ((atTime v n).ledger.book c w).lookup ((v.channel c).values i w lane) = some j ∧
      Q1.Progress.Evening.Birth (v.channel c) i w lane j) ∧
  (∀ d r, let b := channels u h done fit d
          let a := (q.source.provider d).binding
          ∀ j : b.plan.Event r, ∃ e, ∃ p : Actual v d r n e,
            b.Agree a (q.placed.run d) ⟨r,e,p⟩ j ∧
            (∀ f, ∀ y : Actual v d r n f, b.Agree a (q.placed.run d) ⟨r,f,y⟩ j → f = e) ∧
            q.Match (d := d) ⟨r,e,p⟩) ∧
  ∀ d c s r k,
    k < (B.slice c).total d s ∧ ((B.slice c).cfg d r).routed s k = true ↔
    ∃ x : Direct.Row v d n, EveningC.Identifies x c s r k ∧
      EveningC.Audit h.cold (u.bytes d) q.source.g.p q.source.g.x (q.source.m d) (q.source.w d) x ∧
      (∀ y, EveningC.Identifies y c s r k → y = x) ∧ q.Match x

theorem exported : q.Public := by
  have strict := (provider_iff h.cold n).mpr h
  refine ⟨strict,?_,?_,?_⟩
  · intro c i lt w lane asked
    obtain ⟨j,seen,source,_⟩ :=
      Q1.Progress.Evening.Monitor.AllWords.query (c := c) h.cold strict lt asked
    exact ⟨j,seen,source⟩
  · intro d r b _a j
    have clock := fun c => (q.checked.1.projection d c).2.1
    obtain ⟨e,p,agree,only⟩ :=
      b.compareEach (q.source.provider d).binding (q.placed.run d) clock r j
    exact ⟨e,p,agree,only,q.matchRow (d := d) ⟨r,e,p⟩⟩
  · intro d c s r k
    have test := (q.source.provider d).routed done.complete c s r k
    constructor
    · intro ok
      obtain ⟨x,same,fields,one⟩ := test.mp ok
      exact ⟨x,same,fields,one,q.matchRow x⟩
    · rintro ⟨x,same,fields,one,_⟩
      exact test.mpr ⟨x,same,fields,one⟩

#assert_proof_axioms matchRow
#assert_proof_axioms exported
#print axioms exported
end Q1.Progress.Output.Dispatch.Entrance.Supplied
