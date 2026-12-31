import AHViable

/-! Two allowed zero offers to one destination suffice. On a report
read zero is the recorded initial report. On a retirement read zero
forces a no-skip ballot (even if the row has already retired). These
are B's native samples, not edits to the recorded part of the trace. -/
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

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)


namespace Recovery
variable {b : Scanner} {p : Ports} {o : ScanRead}

def pulse (d : D) : Attempt := ⟨.scan d,fun _ => some 0⟩

theorem Good.step (ok : Good b) (p : Ports) (o : ScanRead)
    (agree : ∀ l k r, o.flag l r = o.flag k r) : Good (b.tick p o) := by
  rcases ok with endAt | prior
  · left; simp [Scanner.tick,endAt]
  exact .inr (prior.step p o agree)

theorem fromFree (free : Free b) (p : Ports) (o : ScanRead)
    (miss : ∀ h : b.cursor < 8, ∀ l, o.flag l ⟨b.cursor,h⟩ = false) :
    Good (b.tick p o) := by
  cases stop : b.exited with
  | true => left; simp [Scanner.tick,stop]
  | false =>
    right
    obtain ⟨room,none⟩ := free
    simp only [Scanner.tick,stop,Bool.false_eq_true,↓reduceIte,room,none]
    intro s _ yes
    have wrong := yes _ rfl
    simp [miss] at wrong

theorem pulseRead (init : u.state 0 = World.initial a) (ok : Viable (board u d i))
    (usingPulse : u.offer i = pulse d) : ReadAt u d i := by
  have scan : u.site i = .scan d := by rw [Run.site,usingPulse]; rfl
  constructor
  · rintro s w ⟨t,site,_⟩
    rw [scan] at site
    contradiction
  · intro s r ask
    refine ⟨0,Nat.zero_le _,?_⟩
    have zero : report u d s r 0 = 0 := by rw [report,Run.cut,init]; rfl
    rw [zero]
    rw [scan] at ask
    simp [raw,Run.values,usingPulse,pulse,World.values,ask]
  · exact fun _ => canClose ok (possible u d init i)

theorem uniform (usingPulse : u.offer i = pulse d) (l k : L) (r : R) :
    (scanRead (u.values i) d).flag l r = (scanRead (u.values i) d).flag k r := by
  have ask : (u.state i).asks a l (.scan d) = some (.retired d r) ↔
      (u.state i).asks a k (.scan d) = some (.retired d r) := by
    simp only [World.asks]
    split
    · exact Iff.rfl
    split
    · cases ((u.state i).scan d).flags with
      | none => exact Iff.rfl
      | some f => dsimp only; split <;> split <;> simp
    exact Iff.rfl
  simp only [scanRead,Run.values,usingPulse,pulse,World.values,ask]

theorem seesZero (usingPulse : u.offer i = pulse d) (free : Free (board u d i))
    (h : (board u d i).cursor < 8) (l : L) (live : (board u d i).exited = false) :
    (scanRead (u.values i) d).flag l ⟨(board u d i).cursor,h⟩ = false := by
  have asked : (u.state i).asks a l (.scan d) = some (.retired d ⟨(board u d i).cursor,h⟩) := by
    simp [World.asks,board,show ((u.state i).scan d).exited = false from live,
      show ((u.state i).scan d).cursor < 8 from h,show ((u.state i).scan d).flags = none from free.2]
  simp [scanRead,Run.values,usingPulse,pulse,World.values,asked]

theorem afterPulse (usingPulse : u.offer i = pulse d) :
    board u d (i+1) = (board u d i).tick ((u.state i).ports d) (scanRead (u.values i) d) :=
  Extra.scanStep d i (by rw [Run.site,usingPulse]; rfl)

theorem Near.advance (near : Near (board u d i)) (usingPulse : u.offer i = pulse d) :
    Good (board u d (i+1)) := by
  rw [afterPulse usingPulse]
  rcases near with ok|free
  · exact ok.step _ _ (uniform usingPulse)
  cases live : (board u d i).exited with
  | true => left; simp [Scanner.tick,live]
  | false => exact fromFree free _ _ (fun h l => seesZero usingPulse free h l live)

theorem Viable.advance (ok : Viable (board u d i)) (usingPulse : u.offer i = pulse d) :
    Near (board u d (i+1)) := by
  rcases ok with near | more
  · exact .inl (near.advance usingPulse)
  have room : (board u d i).cursor < 8 := by omega
  cases held : (board u d i).flags with
  | none => exact .inl (Near.advance (.inr ⟨room,held⟩) usingPulse)
  | some f =>
    rw [afterPulse usingPulse]
    cases stop : (board u d i).exited with
    | true => left; left; simp [Scanner.tick,stop]
    | false => right; simp [Free,Scanner.tick,stop,room,held,Scanner.visit,more]

theorem twoPulses (init : u.state 0 = World.initial a) (ok : Reads u d i)
    (before : Viable (board u d i)) (first : u.offer i = pulse d)
    (second : u.offer (i+1) = pulse d) :
    Reads u d (i+2) ∧ Good (board u d (i+2)) := by
  have next := before.advance first
  have prior := nextReads ok (pulseRead init before first)
  exact ⟨nextReads prior (pulseRead init (.inl next) second),next.advance second⟩

#assert_proof_axioms pulseRead
#assert_proof_axioms twoPulses
end Recovery
end Q1.Progress.CreditBridge.Lift
