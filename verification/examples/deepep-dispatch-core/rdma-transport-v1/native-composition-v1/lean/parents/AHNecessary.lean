import AHUnit

/-! Necessary and sufficient criterion for this action-preserving
projection. It is a statement about logical amount membership and the
32-lane exit decision, not physical memory reads-from. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}


theorem expectedPoll (req : Request u d s w i) :
    expected u d s i = [.observe w (u.values i (.credit d s) (activeLane d))] := by
  have asked := (sampled u d s w req).2.1
  obtain ⟨j,site,rfl,_⟩ := req
  rw [site] at asked
  have eq : (u.state (i+1)).wire d s = (u.state i).wire d s := by
    rw [u.next]
    simp [World.advance,site,Site.wire,Wire.attempt,Wire.credit]
  simp [expected,controls,txTags,site,pollTags,markTags,asked,wireTags,eq,ownerTags]

theorem expectedScan (site : u.site i = .scan d) (s : S) :
    expected u d s i = scanTags s (board u d i) ((u.state i).ports d) (scanRead (u.values i) d) := by
  have quiet : wireTags ((u.state i).wire d s) ((u.state (i+1)).wire d s) = [] := by
    rw [u.next]
    simp [World.advance,site,Site.wire,Wire.attempt,wireTags]
  simp [expected,controls,txTags,site,pollTags,markTags,quiet,ownerTags]

theorem reportSite {x : World} {l : L} {a : Input} {k : Site}
    (ask : x.asks a l k = some (.report d r s)) : k = .scan d := by
  cases k with
  | scan e =>
    simp only [World.asks] at ask
    split at ask
    · contradiction
    split at ask
    · cases held : (x.scan e).flags with
      | none => simp [held] at ask
      | some f =>
        cases yes : f l <;> simp [held,yes] at ask
        rw [ask.1]
    · contradiction
  | run e j =>
    cases h : (x.endp e j).owner.phase <;> simp [World.asks,h] at ask
    all_goals split at ask <;> contradiction
  | _ => simp only [World.asks] at ask; first | contradiction | split at ask <;> cases ask

theorem expectedHead
    (ask : (u.state i).asks a (activeLane s) (u.site i) = some (.report d r s)) :
    expected u d s i = [.head r (raw u d s r i)] := by
  have site := reportSite ask
  rw [expectedScan site]
  simp only [site,World.asks,lane_source_active] at ask
  simp only [scanTags,board]
  split at ask
  · contradiction
  rename_i live
  rw [ite_eq_right live]
  split at ask
  · rename_i good
    rw [dite_eq_left good]
    cases held : (u.state i).scan d |>.flags with
    | none => simp [held] at ask
    | some f =>
      cases yes : f (activeLane s) with
      | true => simp [held,yes] at ask
      | false =>
        simp only [held,yes,Bool.false_eq_true,↓reduceIte,Option.some.injEq,Word.report.injEq,
          true_and,and_true] at ask
        subst r
        simp only [yes,Bool.false_eq_true,↓reduceIte,scanRead,lane_source_active]
        rfl
  · contradiction

theorem loadMem (edge : Step g x (.coord (.head r k)) y) : k ∈ x.book.seen r := by
  cases edge with
  | coord scan =>
    simp only [ForwardCredit.Scan,ForwardCredit.Poll.action,History.tick] at scan
    split at scan
    · rename_i condition; exact condition.2
    · contradiction

theorem Coupled.reads (h : Coupled u c d n t fs) : Reads u d n := by
  intro i hi
  constructor
  · intro s w req
    obtain ⟨x,act,y,_,past,step,event,_⟩ := h.unit hi (expectedPoll req)
    obtain ⟨p,op,eq⟩ := asObserve event
    rw [op] at step
    rw [←eq]
    cases step with
    | observe mem => exact past.payments p mem
  · intro s r ask
    obtain ⟨x,act,y,_,past,step,event,_⟩ := h.unit hi (expectedHead ask)
    rw [asHead event] at step
    exact past.reports r _ (loadMem step)
  · intro site live full s sample
    have close : expected u d s i = [.close] := by
      rw [expectedScan site]
      simp [scanTags,live,full]
    obtain ⟨x,act,y,before,_,step,event,after⟩ := h.unit hi close
    rw [asClose event] at step
    have yes : (board u d (i+1)).exited = true :=
      after.scanner.exit.symm.trans (mustStop step (before.scanner.sample.trans sample))
    cases agree : (board u d i).empty with
    | true => rfl
    | false =>
      unfold board at *
      rw [Extra.scanStep d i site] at yes
      simp [Scanner.tick,live,full,Scanner.finish,agree] at yes

theorem iffReads (u : Run a) (init : u.state 0 = World.initial a) (c d : D) (n : Nat) :
    (∃ t fs, Coupled u c d n t fs) ↔ Reads u d n := by
  constructor
  · rintro ⟨_,_,h⟩; exact h.reads
  exact exactPrefix u init c d n

#assert_proof_axioms Coupled.reads
#assert_proof_axioms iffReads
#print axioms iffReads
end Q1.Progress.CreditBridge.Lift
