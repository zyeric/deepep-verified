import AHWire

/-! F2 history transitions chosen at the very attempts that read the
flag and (if needed) the report. A skipped visit contributes no second
sample. Positive credit is appended only by the closing transition. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit (Scan Poll)
variable {b : Scanner} {s : S} {z : F} {k : Nat} {g : Spec 8}
  {w : Wire} {c : Credit 8} {p : Ports} {o : ScanRead} {r : R}

def Fits (s : S) (b : Scanner) (z : F) (w : Wire) :=
  Aligned s b z.book.cell ∧ Dues z.book.issues w.applied w.grants (b.issued s)

def ChangeScan (g : Spec 8) (z : F) (s : S) (b b' : Scanner) (w : Wire) (l : List Tag) :=
  ∃ h t, Local g z {z with book := h,now := t} l ∧ Aligned s b' h.cell ∧
    Dues h.issues w.applied (w.credit (b.issued s) (b'.issued s)).grants (b'.issued s)

theorem ChangeScan.idle (g : Spec 8) (h : Fits s b z w)
    {b' : Scanner} (eq : b'.issued s = b.issued s) (mapped : Aligned s b' z.book.cell) :
    ChangeScan g z s b b' w [] :=
  ⟨z.book,z.now,Local.nil _ _,mapped,by simpa [Wire.credit,eq] using h.2⟩

theorem ChangeScan.quiet (h : Fits s b z w) {b' : Scanner}
    (eq : b'.issued s = b.issued s) {book : Book} {op : Poll 8}
    (e : Scan g z.book z.now op book) (same : book.issues = z.book.issues)
    (mapped : Aligned s b' book.cell) :
    ChangeScan g z s b b' w (tag (.coord op)) := by
  have step : Step g z (.coord op) {z with book := book,now := z.now+1} := .coord e
  exact ⟨_,_,Local.single step (by intro _ _ bad; cases bad),mapped,
    by simpa [Wire.credit,eq,same] using h.2⟩

def completeBook (z : F) (c : Credit 8) : Book :=
  {z.book with cell := c,clock := z.now,issues := if z.book.cell.head < c.head then
    ⟨z.book.cell,c,z.book.done,z.now⟩ :: z.book.issues else z.book.issues}

theorem ChangeScan.finish (h : Fits s b z w) {b' : Scanner} {next : Credit 8}
    (time : z.book.clock ≤ z.now)
    (e : z.book.cell.coordinate .minimum g.chunk .finish = some next)
    (inc : b.issued s ≤ b'.issued s)
    (mapped : Aligned s b' next) : ChangeScan g z s b b' w [.close] := by
  let t := completeBook z next
  have scan : Scan g z.book z.now .close t := by
    simp only [Scan,Poll.action,History.tick,ite_eq_left time,ForwardCredit.Spec.config,e]
    rfl
  have step : Step g z (.coord .close) {z with book := t,now := z.now+1} := .coord scan
  refine ⟨_,_,Local.single step (by intro _ _ bad; cases bad),mapped,?_⟩
  let bill : Issue := ⟨z.book.cell,next,z.book.done,z.now⟩
  by_cases rose : b.issued s < b'.issued s
  · have queue := h.2.push bill h.1.issued
    simp only [t,completeBook,Wire.credit,h.1.issued,mapped.issued,rose,↓reduceIte]
    simpa only [bill,mapped.issued] using queue
  have eq := Nat.le_antisymm inc (Nat.le_of_not_gt rose)
  simpa [t,completeBook,Wire.credit,h.1.issued,mapped.issued,eq] using h.2

theorem readFlag (g : Spec 8) (h : Fits s b z w) (on : b.exited = false)
    (atR : b.cursor = r.val) (blank : b.flags = none)
    (retired : z.book.cell.retired r = (p r).retired) (o : ScanRead) :
    ChangeScan g z s b (b.observe p o r) w [.flag r (o.flag (activeLane s) r && (p r).retired)] := by
  obtain ⟨issued,pos,wait,sample,exit⟩ := h.1
  simp only [cursor,awaiting,blank,atR] at pos wait
  cases flag : o.flag (activeLane s) r && (p r).retired with
  | false =>
    let book : Book := {z.book with cell := {z.book.cell with readingHead := true}}
    have scan : Scan g z.book z.now (.flag r false) book := by
      simp [Scan,Poll.action,History.tick,Credit.coordinate,exit,on,pos,wait,book]
    refine ChangeScan.quiet (b' := b.observe p o r) h rfl scan rfl ?_
    constructor <;> simp [book,cursor,awaiting,Scanner.observe,flag,issued,pos,sample,exit,atR]
  | true =>
    let book : Book := {z.book with cell := {z.book.cell with cursor := z.book.cell.cursor+1}}
    have yes := (Bool.and_eq_true_iff.mp flag).2
    have scan : Scan g z.book z.now (.flag r true) book := by
      simp [Scan,Poll.action,History.tick,Credit.coordinate,exit,on,pos,wait,retired,yes,book]
    refine ChangeScan.quiet (b' := b.observe p o r) h rfl scan rfl ?_
    constructor <;> simp [book,cursor,awaiting,Scanner.observe,flag,issued,pos,wait,sample,exit,atR]

theorem skip (g : Spec 8) (h : Fits s b z w) {f : L → Bool}
    (held : b.flags = some f) (yes : f (activeLane s) = true) (p o r) :
    ChangeScan g z s b (b.visit p o r f) w [] := by
  obtain ⟨issued,pos,wait,sample,exit⟩ := h.1
  simp [cursor,awaiting,held,yes] at pos wait
  refine ChangeScan.idle g h rfl ?_
  constructor <;> simp [cursor,awaiting,Scanner.visit,yes,issued,pos,wait,sample,exit]

theorem readHead (g : Spec 8) (h : Fits s b z w) (on : b.exited = false)
    (atR : b.cursor = r.val) {f : L → Bool} (held : b.flags = some f)
    (no : f (activeLane s) = false) (given : z.book.cell.reported r = (p r).report s)
    (mem : min (o.head (activeLane s) r) ((p r).report s) ∈ z.book.seen r) :
    ChangeScan g z s b (b.visit p o r f) w
      [.head r (min (o.head (activeLane s) r) ((p r).report s))] := by
  obtain ⟨issued,pos,wait,sample,exit⟩ := h.1
  simp [cursor,awaiting,held,no,atR] at pos wait
  let amount := min (o.head (activeLane s) r) ((p r).report s)
  let book : Book := {z.book with cell := {z.book.cell with
    cursor := z.book.cell.cursor+1,readingHead := false,
    sample := some (Credit.merge .minimum z.book.cell.sample amount)}}
  have scan : Scan g z.book z.now (.head r amount) book := by
    simp [amount,Scan,Poll.action,History.tick,Credit.coordinate,exit,on,pos,mem,wait,given,book,Nat.min_le_right]
  refine ChangeScan.quiet (b' := b.visit p o r f) h rfl scan rfl ?_
  constructor <;> simp [cursor,awaiting,Scanner.visit,book,amount,no,issued,pos,sample,exit,atR]

theorem closeScan (chunk : g.chunk = 2) (h : Fits s b z w) (on : b.exited = false)
    (endAt : b.cursor = 8) (blank : b.flags = none)
    (together : b.sample (activeLane s) = none → b.empty = true) (time : z.book.clock ≤ z.now) :
    ChangeScan g z s b b.finish w [.close] := by
  obtain ⟨issued,pos,wait,sample,exit⟩ := h.1
  simp [cursor,awaiting,blank,endAt] at pos wait
  cases empty : b.empty with
  | true =>
    have no := (Scanner.empty_iff b).mp empty (activeLane s)
    have step : z.book.cell.coordinate .minimum g.chunk .finish =
        some {z.book.cell with stopped := true} := by
      simp [Credit.coordinate,exit,on,pos,wait,sample,no]
    refine ChangeScan.finish h time step ?_ ?_
    · simp [Scanner.finish,empty]
    constructor <;> simp [cursor,awaiting,Scanner.finish,empty,issued,pos,wait,sample,blank,endAt]
  | false =>
    cases obs : b.sample (activeLane s) with
    | none => exact (Bool.false_ne_true (empty.symm.trans (together obs))).elim
    | some m =>
      let t := {z.book.cell with
        head := Credit.commitHead .minimum 2 z.book.cell.head m
        cursor := 0
        sample := none}
      have step : z.book.cell.coordinate .minimum g.chunk .finish = some t := by
        simp [t,Credit.coordinate,exit,on,pos,wait,sample,obs,chunk]
      refine ChangeScan.finish h time step ?_ ?_
      · simp only [Scanner.finish,empty,Bool.false_eq_true,ite_false,Scanner.paid,obs,Credit.commitHead]
        split <;> omega
      constructor <;> simp [t,cursor,awaiting,Scanner.finish,Scanner.paid,obs,empty,issued,wait,exit,on]

#assert_proof_axioms readFlag
#assert_proof_axioms readHead
#assert_proof_axioms closeScan
end Q1.Progress.CreditBridge.Lift
