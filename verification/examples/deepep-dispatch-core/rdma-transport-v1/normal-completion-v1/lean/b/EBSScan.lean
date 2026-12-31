import EBSBase

/-! One actual split scanner action at the original attempt index. A
true flag consumes the row immediately in Readers.History. The matching
Q1 visit subsequently contributes no second sample. -/
namespace Q1.Progress.Output.Evening.Sender
open CommVerify.DeepEP.Normal
open CommVerify.Readers (Credit)
open CommVerify.Readers.History (tick Action)
open N9.CoordinatorWindow.Projected (activeLane)
open CreditBridge.Lift (Aligned cursor awaiting)

variable {s : S} {r : R} {g : Config} {p : Ports} {b b' : Scanner}
  {x y z : Book} {i : Nat} {ops ops' : Tape}

abbrev Played (g : Config) (ops : Tape) (x y : Book) :=
  CommVerify.replay (tick g) ops x = some y

theorem join (first : Played g ops x y) (second : Played g ops' y z) :
    Played g (ops ++ ops') x z := by
  unfold Played at *
  induction ops generalizing x with
  | nil => exact (Option.some.inj first).symm ▸ second
  | cons a as ih =>
    cases eq : tick g a x with
    | none => simp [CommVerify.replay,eq] at first
    | some w =>
      simp only [List.cons_append,CommVerify.replay,eq,Option.bind_some] at first ⊢
      exact ih first

theorem one {a : Action 8} (h : tick g a x = some y) : Played g [a] x y := by
  simp [Played,CommVerify.replay,h]

structure View (s : S) (b : Scanner) (p : Ports) (z : Book) : Prop where
  scan : Aligned s b z.cell
  reported : ∀ r, z.cell.reported r = (p r).report s
  retired : ∀ r, z.cell.retired r = (p r).retired
  done : ∀ r, z.done r = (p r).report s

def addition (i a b : Nat) : List Chain.Channel.Grant := if a < b then [(b,i)] else []

def Scanned (g : Config) (s : S) (b b' : Scanner) (p : Ports) (i : Nat) (z : Book) (l : Tape) :=
  ∃ y, Played g l z y ∧ View s b' p y ∧ y.clock ≤ i ∧ y.seen = z.seen ∧
    Chain.Channel.entries y = Chain.Channel.entries z ++ addition i (b.issued s) (b'.issued s)

theorem quiet (g : Config) (h : View s b p z) (time : z.clock ≤ i)
    (eq : b'.issued s = b.issued s) (mapped : Aligned s b' z.cell) :
    Scanned g s b b' p i z [] :=
  ⟨z,rfl,⟨mapped,h.reported,h.retired,h.done⟩,time,rfl,by simp [addition,eq]⟩

theorem readFlag (g : Config) (h : View s b p z) (time : z.clock ≤ i)
    (on : b.exited = false) (atR : b.cursor = r.val) (blank : b.flags = none) (o : ScanRead) :
    Scanned g s b (b.observe p o r) p i z [.flag r (o.flag (activeLane s) r && (p r).retired)] := by
  obtain ⟨issued,pos,wait,sample,exit⟩ := h.scan
  simp only [cursor,awaiting,blank,atR] at pos wait
  cases flag : o.flag (activeLane s) r && (p r).retired with
  | false =>
    let y : Book := {z with cell := {z.cell with readingHead := true}}
    have step : tick g (.flag r false) z = some y := by
      simp [tick,Credit.coordinate,exit,on,pos,wait,y]
    refine ⟨y,one step,⟨?_,h.reported,h.retired,h.done⟩,time,rfl,?_⟩
    · constructor <;> simp [y,cursor,awaiting,Scanner.observe,flag,issued,pos,sample,exit,atR]
    · simp [y,Chain.Channel.entries,addition,Scanner.observe]
  | true =>
    let y : Book := {z with cell := {z.cell with cursor := z.cell.cursor+1}}
    have yes := (Bool.and_eq_true_iff.mp flag).2
    have step : tick g (.flag r true) z = some y := by
      simp [tick,Credit.coordinate,exit,on,pos,wait,h.retired,yes,y]
    refine ⟨y,one step,⟨?_,h.reported,h.retired,h.done⟩,time,rfl,?_⟩
    · constructor <;> simp [y,cursor,awaiting,Scanner.observe,flag,issued,pos,wait,sample,exit,atR]
    · simp [y,Chain.Channel.entries,addition,Scanner.observe]

theorem skip (g : Config) (h : View s b p z) (time : z.clock ≤ i) {f : L → Bool}
    (held : b.flags = some f) (yes : f (activeLane s) = true) (o r) :
    Scanned g s b (b.visit p o r f) p i z [] := by
  obtain ⟨issued,pos,wait,sample,exit⟩ := h.scan
  simp [cursor,awaiting,held,yes] at pos wait
  refine quiet g h time rfl ?_
  constructor <;> simp [cursor,awaiting,Scanner.visit,yes,issued,pos,wait,sample,exit]

theorem readHead (g : Config) (h : View s b p z) (time : z.clock ≤ i)
    (on : b.exited = false) (atR : b.cursor = r.val) {f : L → Bool} (held : b.flags = some f)
    (no : f (activeLane s) = false) (o : ScanRead)
    (mem : min (o.head (activeLane s) r) ((p r).report s) ∈ z.seen r) :
    Scanned g s b (b.visit p o r f) p i z [.load r (min (o.head (activeLane s) r) ((p r).report s))] := by
  obtain ⟨issued,pos,wait,sample,exit⟩ := h.scan
  simp [cursor,awaiting,held,no,atR] at pos wait
  let amount := min (o.head (activeLane s) r) ((p r).report s)
  let y : Book := {z with cell := {z.cell with
    cursor := z.cell.cursor+1,readingHead := false,
    sample := some (Credit.merge .minimum z.cell.sample amount)}}
  have step : tick g (.load r amount) z = some y := by
    simp [amount,tick,Credit.coordinate,exit,on,pos,mem,wait,h.reported,y,Nat.min_le_right]
  refine ⟨y,one step,⟨?_,h.reported,h.retired,h.done⟩,time,rfl,?_⟩
  · constructor <;> simp [cursor,awaiting,Scanner.visit,y,amount,no,issued,pos,sample,exit,atR]
  · simp [y,Chain.Channel.entries,addition,Scanner.visit]

#assert_proof_axioms join
#assert_proof_axioms readFlag
#assert_proof_axioms readHead
end Q1.Progress.Output.Evening.Sender
