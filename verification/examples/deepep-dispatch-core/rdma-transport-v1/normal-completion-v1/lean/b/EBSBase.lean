import AHTags
import ChainHistory

/-! Extract the chronological history actions from the original attempts.
Each advance of a report completes its full half-open interval, including
misses. Each completion is placed at that very report, without claiming an
extra device access. Scanner operands are the existing F2 tags. -/
namespace Q1.Progress.Output.Evening.Sender
open CommVerify.DeepEP.Normal
open CommVerify.Readers.History (Action)
open CreditBridge (board)
open CreditBridge.Lift (Tag scanTags)
open Extra.Fifo (report)

abbrev Tape := Chain.Channel.Tape
abbrev Book := CommVerify.Readers.History.State 8
abbrev Config := CommVerify.Readers.History.Config 8

def action (i : Nat) : Tag → List (Action 8)
  | .flag r v => [.flag r v]
  | .head r k => [.load r k]
  | .close => [.commit i]
  | _ => []

def polls (i : Nat) (s : S) (b : Scanner) (p : Ports) (o : ScanRead) : Tape :=
  (scanTags s b p o).flatMap (action i)

def actor : Site → R
  | .run _ r | .waitCopy _ r => r
  | _ => 0

def block (r : R) (lo hi : Nat) : Tape :=
  if lo < hi then (List.range' lo (hi-lo)).map (Action.complete r) ++ [.report r hi] else []

def leave (r : R) (before after : Bool) : Tape :=
  if before = false ∧ after = true then [.retire r] else []

variable {a : Input} (u : Run a) (d : D) (s : S)

def retired (r : R) (i : Nat) := ((u.state i).ports d r).retired

def votes (i : Nat) : Tape :=
  if u.site i = .scan d then polls i s (board u d i) ((u.state i).ports d)
      (scanRead (u.values i) d) else []

def rows (i : Nat) : Tape :=
  let r := actor (u.site i)
  block r (report u d s r i) (report u d s r (i+1)) ++
    leave r (retired u d r i) (retired u d r (i+1))

def tape (n : Nat) : Tape :=
  (List.range n).flatMap fun i => votes u d s i ++ rows u d s i

def reported (r : R) (n : Nat) : List Nat :=
  (List.range n).filterMap fun i =>
    if report u d s r i < report u d s r (i+1) then some (report u d s r (i+1)) else none

theorem tapeStep (i : Nat) : tape u d s (i+1) = tape u d s i ++
    (votes u d s i ++ rows u d s i) := by
  simp [tape,List.range_succ]

theorem untouched {i : Nat} {r : R} (diff : actor (u.site i) ≠ r) :
    report u d s r (i+1) = report u d s r i ∧ retired u d r (i+1) = retired u d r i := by
  have notHere : u.site i ≠ ownerSite d r (u.owner d r i) := by
    intro eq
    apply diff
    rw [eq,ownerSite]
    split <;> rfl
  have eq : u.owner d r (i+1) = u.owner d r i := by
    rw [Run.owner,u.next]
    exact ownerFrame _ _ _ _ d r notHere
  exact ⟨congrArg (fun x : N9.ForwarderBatch.State => x.rdmaHead s) eq,
    congrArg N9.ForwarderBatch.State.retiredBit eq⟩

theorem reportsAppend (x y : Tape) (r : R) :
    Chain.Channel.reports (x ++ y) r = Chain.Channel.reports x r ++ Chain.Channel.reports y r :=
  List.filterMap_append

theorem noVotes (i : Nat) (r : R) :
    Chain.Channel.reports (votes u d s i) r = [] := by
  have blank (ts : List Tag) : Chain.Channel.reports (ts.flatMap (action i)) r = [] := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.flatMap_cons,reportsAppend,ih,List.append_nil]
      cases t <;> rfl
  unfold votes
  split
  · exact blank _
  · rfl

theorem reportBlock (k r : R) (lo hi : Nat) :
    Chain.Channel.reports (block k lo hi) r =
    if lo < hi ∧ k = r then [hi] else [] := by
  have none (l : List Nat) : Chain.Channel.reports (l.map (Action.complete k)) r = [] := by
    induction l with
    | nil => rfl
    | cons j l ih => exact ih
  by_cases lt : lo < hi
  · rw [block,ite_eq_left lt,reportsAppend,none,List.nil_append]
    by_cases eq : k = r <;> simp [Chain.Channel.reports,lt,eq]
  · simp [block,lt,Chain.Channel.reports]

theorem reportRow (r : R) (i : Nat) :
    Chain.Channel.reports (rows u d s i) r =
      if report u d s r i < report u d s r (i+1) then [report u d s r (i+1)] else [] := by
  have none (k : R) (x y) : Chain.Channel.reports (leave k x y) r = [] := by
    unfold leave
    split <;> rfl
  unfold rows
  dsimp only
  rw [reportsAppend,none,List.append_nil,reportBlock]
  by_cases eq : actor (u.site i) = r
  · simp [eq]
  · simp [eq,(untouched u d s eq).1]

theorem reports (r : R) (n : Nat) :
    Chain.Channel.reports (tape u d s n) r = reported u d s r n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [tapeStep,reportsAppend,ih,reportsAppend,noVotes,List.nil_append,reportRow,
      reported,reported,List.range_succ,List.filterMap_append]
    by_cases h : report u d s r i < report u d s r (i+1) <;>
      simp only [h,↓reduceIte,List.filterMap_cons,List.filterMap_nil]

#assert_proof_axioms untouched
#assert_proof_axioms reports
#print axioms reports
end Q1.Progress.Output.Evening.Sender
