import EVFrontier
import EVEight

/-! A closed model gives one resolved execution. The same H,Y support
all logical postings, every retained cut and every finite inverse query.
When a second execution is compared, it has its own H',Y'. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 36500000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

structure Resolved (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) :
    Prop extends Realized z p H Y where
  order : SourceOrder z p H Y
  timing : Transit.Scheduled v
  waiting : ∀ w : Pair.Trace B, ∀ n, Viability.PairedSame w v n →
    ∀ k, k ≤ n → Frontier z p H Y w k
  balance : Billing z p H Y
  placements : ∀ d r, Directory z p H Y d r
  copied : ∀ d, ∀ x : Visit v d m, VisitWait z p H Y x
  experts : ExpertRows z p H Y ↔ u.Routed
  site : ∀ d r s t, Present z p H Y d r s t ↔ wants B d r s t
  answer : ∀ d r s t f b, Lookup.answer z.observers d r s t f = some b ↔
    Present z p H Y d r s t ∧ b = outputWord u d r s t f
  compare : ∀ w : Pair.Trace B, ∀ n, ∀ h' : Provider w n, ∀ done' : w.Finished n,
    ∀ z' : Supplied u fit h' done', ∀ p' : Posting w, ∀ H' Y', Realized z' p' H' Y' →
    ∀ d r s t j,
    (RowEntry z p H Y d r (s,t) j ↔ RowEntry z' p' H' Y' d r (s,t) j) ∧
    ∀ f, Lookup.answer z.observers d r s t f = Lookup.answer z'.observers d r s t f

theorem resolve (g : Realized z p H Y) : Resolved z p H Y :=
  ⟨g,sourceOrder g.strength.fixed g.recorded,
    (Transit.services h.cold).mpr g.strength.fixed.base.endpoint.progress.service,
    fun _ _ same _ le => frontier g same le,billing g,directory g,
    fun _ x => visitWait g.strength.fixed g.recorded x,experts_iff g,present_iff g,
    answer_iff g,fun _ _ _ _ _ _ _ _ g' => compareRows g g'⟩

theorem resolved_iff (strong : Strength z) :
    Resolved z p H Y ↔ BasisGraph z p H Y :=
  ⟨fun r => r.recorded.toBasisGraph,fun b => resolve ((realized_iff strong).mpr b)⟩

/-- Existence and uniqueness of the checked writer choice and its
minimum joined execution at every fixed logical posting. -/
theorem allPostings (strong : Strength z) (p : Posting v) :
    ∃ H Y, Resolved z p H Y ∧ ∀ J Z, BasisGraph z p J Z → H = J ∧ Y = Z := by
  obtain ⟨H0,Y0,base⟩ := strong.allGraphs p
  have g := (resolved_iff strong).mpr base
  exact ⟨H0,Y0,g,g.determined⟩

#assert_proof_axioms resolve
#assert_proof_axioms resolved_iff
#assert_proof_axioms allPostings
#print axioms resolve
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
