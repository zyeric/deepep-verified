import AHApproval

/-! A B copy is one event shared by both columns, with F2's distinct
NVL credit receipt drawn from the very same global prefix. A stopped
scan establishes report and output-tail coverage only. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

open Extra.Fifo (At Cross)
open ForwardCredit.Pipeline (toJoint toPair)
open ForwardCredit.Joint (takeColumn)
open ForwardCredit (Origin Vote)
variable {n j q token b k : Nat} {w : W} {r : R}


variable {e : N9.ForwarderBatch.Event}

theorem expectRow (event : u.event d r i = some e) (s : S) :
    expected u d s i = [.row r e] := by
  have site := ((u.logged d r i).mp (by rw [event]; rfl)).1
  unfold ownerSite at site
  have wire : (u.state (i+1)).wire d s = (u.state i).wire d s := by
    rw [u.next]
    split at site <;> simp [World.advance,site,Site.wire,Wire.attempt,Wire.credit]
  unfold Run.event at event
  split at site <;> rw [site] at event <;>
    simp only [expected,ownerTags,controls,txTags,site,pollTags,markTags,wire,
      wireTags,event,peerTags] <;> simp

theorem Coupled.reader (h : Coupled u c d n t fs) (lt : i < n)
    (event : u.event d r i = some e) :
    ∃ p f act z, Occurs u c d i 0 fs p f act z ∧
      (p.input 0).lane r = u.owner d r i ∧
      ForwardCredit.Pipeline.localOp r act = .upstream (.reader r e) := by
  obtain ⟨p,f,act,z,occ,here,mem⟩ := h.locate lt (expectRow event 0)
  exact ⟨p,f,act,z,occ,here.lane r,(asRow mem).resolve_right (fun ne => ne rfl)⟩

theorem Coupled.copy (h : Coupled u c d n t fs) (lt : i < n)
    (event : u.event d r i = some (.copyToNvl s j k)) :
    let lane := u.owner d r i
    k = lane.nvlTail % 4 ∧
    ∃ p f act z, Occurs u c d i 0 fs p f act z ∧
      ForwardCredit.Pipeline.localOp r act = .upstream (.reader r (.copyToNvl s j k)) ∧
      CommVerify.RingProtocol.Grant 4 lane.nvlTail lane.nvlHead
        (ForwardCredit.Pipeline.Receipt (a.policy d) f r lane.nvlHead) := by
  obtain ⟨p,f,act,z,occ,lane,op⟩ := h.reader lt event
  obtain ⟨slot,receipt⟩ :=
    ForwardCredit.Pipeline.peer (layout a c d) occ.2.1 occ.2.2.1 op
  rw [lane] at slot receipt
  exact ⟨slot,p,f,act,z,occ,op,receipt⟩

theorem Coupled.stop (h : Coupled u c d n t fs)
    (endAt : (board u d n).exited = true) :
    (∀ r, ((u.state n).endp d r).window.tail = a.rows d r) ∧
    ∀ s, let p := column a (u.state n) c d s
      p.published = p.total ∧ p.sent = p.total ∧ p.ready = p.total ∧
      ∀ r, p.retired r = true ∧ p.report r = p.total ∧ p.complete r = p.total := by
  have stopped := (h.snapshot.sources 0).scanner.exit.trans endAt
  obtain ⟨tails,cols⟩ := ForwardCredit.Pipeline.stopped (layout a c d) h.path (src := 0) stopped
  constructor
  · intro r
    rw [←h.snapshot.outputs]
    exact (tails r).trans ((layout a c d).2 r).total.symm
  intro s
  rw [←(h.snapshot.sources s).port (u.sound n) c]
  exact cols s

#assert_proof_axioms Coupled.reader
#assert_proof_axioms Coupled.copy
#assert_proof_axioms Coupled.stop
end Q1.Progress.CreditBridge.Lift
