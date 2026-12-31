import LWActive
import LWStableRead

/-! One completed graph answers every row already consumed at a prefix.
The cut of this graph need not be after the queried prefix. Actual
logical executions and distinct continuations are quantified separately. -/
namespace Q1.Progress.Output.Dispatch.Late.PrefixData
open Entrance
open CommVerify.DeepEP.Normal (Q)
open CommVerify.EventGraph (Consistent Execution)
open _root_.W2.Stream
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 65536
set_option maxHeartbeats 10800000

variable {B : Launch} {v w : Pair.Trace B} {n k : Nat} {d : D}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider w k} {done : w.Finished k}
    (cold : v.state 0 = Pair.initial B)

include cold in
theorem retainedLine (same : Viability.PairedSame v w n) (stop : w.Finished k)
    (x : Direct.Row v d n) {t : Clocks} (seen : EveningC.At x t) :
    Line w d x.r k x.item t := by
  have init := same.1.symm.trans cold
  have later : w.Finished (max n k) := Native.persists w init stop (Nat.le_max_right n k)
  have row := W2Cut.lineAcross cold same (Nat.le_max_left n k) seen
  exact CompletedCuts.observed (atCut init later) (atCut init stop) row

/-- The active logical read for an earlier row has a concrete counterpart
on this one supplied graph. Labels compare across different event types. -/
def Backs (n : Nat) (q : Supplied u fit h done) :=
  ∀ d, ∀ x : Direct.Row v d n, ∀ t, ∀ seen : EveningC.At x t,
    ∃ a : Actual w d x.r k x.item,
      let y : Direct.Row w d k := ⟨x.r,x.item,a⟩
      ∃ j l, ∃ ev : EvidenceAt q y j t l,
        (∀ rule : Posting w, Tracks q rule y ev) ∧
        ∀ mode : Mode,
          let p := mode.policy v
          let z := mode.policy w
          let e := endedRow x seen
          let e' := endedRow y ev.path.batch.line
          ∀ X : Execution (Event p) Nat, Consistent (prefixAt u.bytes cold p n) X →
          ∀ f, let key := x.item.key B
               let sample := DHost.sample (q.observers.host d) y f
               let view0 := q.placed.view (rings u h done fit)
               let send := (view0.port d).capture.ev j.1 x.r (.emit j.2 f)
               let value := X.readValue (fetch p e f)
               X.readsFrom (fetch p e f) = _root_.W2.Stream.emit p e f ∧
               _root_.W2.Stream.label p (fetch p e f) = _root_.W2.Stream.label z (fetch z e' f) ∧
               _root_.W2.Stream.label p (_root_.W2.Stream.emit p e f) = _root_.W2.Stream.label z (_root_.W2.Stream.emit z e' f) ∧
               q.source.g.x.readsFrom sample = send ∧
               q.source.g.x.readsFrom ((q.source.m d).read y (.output f)) = send ∧
               value = q.source.g.x.readValue sample ∧
               value = Q.spec ((u.bytes d).input x.r) key.1 key.2 f ∧
               Lookup.answer q.observers d x.r key.1 key.2 f = some value

theorem backs (same : Viability.PairedSame v w n) (q : Supplied u fit h done) :
    Backs cold n q := by
  intro d x t seen
  have after := retainedLine cold same done x seen
  let y : Direct.Row w d k := ⟨x.r,x.item,after.observed⟩
  obtain ⟨j,s,l,ev,_⟩ := entry q y
  have eq : t = s := after.unique ev.path.batch.line
  subst s
  refine ⟨after.observed,j,l,ev,fun rule => tracks q rule y ev,?_⟩
  intro mode
  dsimp only
  let p := mode.policy v
  let z := mode.policy w
  let e := endedRow x seen
  let e' := endedRow y ev.path.batch.line
  intro X ok f
  have read := (_root_.W2.Stream.observed ok e seen.ended (.x 0) 0 f).2.2
  let Y := history u.bytes h.cold z n
  have yes : Consistent (prefixAt u.bytes h.cold z n) Y := (logical u h.cold z).2.1 n
  obtain ⟨b,_,_,_,only,_,_,_,value⟩ :=
    stableReads u cold n w same n (Nat.le_refl n) mode X ok Y yes _ read.read
  have matchEvent : fetch z e' f = b := only _ rfl
  rw [← matchEvent] at value
  have bridge := (_root_.W2.Stream.finishAgreement q yes y ev.path.batch.line seen.ended (.x 0) 0 f).2.2.2.2.1
  have matchHost := value.symm.trans bridge
  obtain ⟨_,host,device,_,spec,answer⟩ := ev.readback f
  exact ⟨read.source,rfl,rfl,host,device,matchHost,matchHost.trans spec,
    answer.trans (congrArg some matchHost.symm)⟩

def Backable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d) (n : Nat) :=
      ∃ w : Pair.Trace B, Viability.PairedSame v w n ∧
      ∃ m k, ∃ cut : Cut w k, ∃ p : Provider w k, ∃ a : Source w k u,
      ∃ q : Supplied u fit p cut.done, ∃ control : ControlAt w m k,
        ModelAt u fit p cut.done a q ∧ Timeline control q ∧ Joined m q ∧ Backs cold n q

/-- Non-vacuity. One graph is selected before all rows and all
consistent executions of this actual finite prefix. -/
theorem backing_iff (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d) (n : Nat) :
    Provider v n ↔ Backable cold u fit n := by
  constructor
  · intro supply
    obtain ⟨w,_,same,⟨m,k,cut,p,a,q,control,model,calendar⟩,_⟩ :=
      (preserving_iff u cold fit n).mpr supply
    exact ⟨w,same,m,k,cut,p,a,q,control,model,calendar,joined q control.first,backs cold same q⟩
  rintro ⟨w,same,m,k,cut,p,a,q,control,model,_⟩
  have good := (necessary (finishAt cut control.fixed p control.first model)).2.2
  exact Timeout.preserve ((prefixes_iff cut.cold).mp good n) (_root_.W2.Stream.reverse same)

#assert_proof_axioms retainedLine
#assert_proof_axioms backs
#assert_proof_axioms backing_iff
#print axioms backs
#print axioms backing_iff
end Q1.Progress.Output.Dispatch.Late.PrefixData
