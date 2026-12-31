import AHMemory

/-! Strip internal issue and clock witnesses only. Each B tick specifies
an exact finite list of observable F2 actions in each column. Idle frames
in the other column are erased. No extra reads or payments are allowed. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open N9.ForwarderBatch (Event)
open ForwardCredit.Pipeline (Op Record)
open InFlight.Product (LocalOp)
abbrev Global := Record 8
abbrev Move := Op 8

inductive Tag
  | row (r : R) (e : Event)
  | flag (r : R) (bit : Bool)
  | head (r : R) (v : Nat)
  | close
  | applyCredit (pre post : Nat)
  | observe (w : W) (amount : Nat)
  | land (w : W) (ticket : Nat)
  | advance
  | post (published : Nat)
  | receive (r : R) (done : Nat)
  deriving DecidableEq, Repr

def tag : A → List Tag
  | .reader r e => [.row r e]
  | .coord (.flag r v) => [.flag r v]
  | .coord (.head r k) => [.head r k]
  | .coord .close => [.close]
  | .applyCredit p => [.applyCredit p.pre.head p.post.head]
  | .observe w p => [.observe w p.amount]
  | .land w j => [.land w j]
  | .advance => [.advance]
  | .post k => [.post k]
  | .idle => []

def tags (s : S) : Move → List Tag
  | .senders f => tag (f s)
  | .receive r k => [.receive r k]

def labels (s : S) (xs : List Global) := xs.flatMap fun e => tags s e.action

def scanTags (s : S) (b : Scanner) (p : Ports) (o : ScanRead) : List Tag :=
  if b.exited then []
  else if h : b.cursor < 8 then
    let r : R := ⟨b.cursor,h⟩
    let l := activeLane s
    match b.flags with
    | none => [.flag r (o.flag l r && (p r).retired)]
    | some f => if f l then [] else [.head r (min (o.head l r) ((p r).report s))]
  else [.close]

def wireTags (x y : Wire) : List Tag :=
  List.replicate (y.sent - x.sent) .advance ++
  (if x.published < y.published then [.post y.published] else []) ++
  (if x.applied < y.applied then [.applyCredit x.applied y.applied] else [])

instance (x : World) (d : D) (s : S) (j : Nat) : Decidable (covered x d s j) := by
  unfold covered; infer_instance

def markTags (a : Input) (d : D) (s : S) (x y : World) : Site → List Tag
  | .mark p t e =>
    let j := a.ticket d s t
    if p = s ∧ e = d ∧ ¬covered x d s j ∧ covered y d s j then [.land (Input.warp t) j] else []
  | _ => []

def pollTags (a : Input) (d : D) (s : S) (x : World) (read : Values) : Site → List Tag
  | .start p t =>
    if p = s ∧ x.asks a (activeLane d) (.start p t) = some (.credit d s)
    then [.observe (Input.warp t) (read (.credit d s) (activeLane d))] else []
  | _ => []

def peerTags (x : Endpoint) (r : R) (ev : Option Event) (o : PortOp) : List Tag :=
  match ev with
  | some e => [.row r e]
  | none => match o, x.copying with
    | .finishRead, some k => [.receive r k]
    | _, _ => []

def ownerTags (a : Input) (d : D) (x : World) (k : Site) (read : Values) : List Tag :=
  let one := fun r =>
    let p := x.endp d r
    let op := k.port read d r
    peerTags p r (p.event a d r (x.tails d) op) op
  match k with
  | .run e r | .waitCopy e r | .receive e r | .finishRead e r => if e = d then one r else []
  | _ => []

variable {a : Input} (u : Run a) (d : D) (s : S) (i : Nat)

def txTags :=
  pollTags a d s (u.state i) (u.values i) (u.site i) ++
  markTags a d s (u.state i) (u.state (i+1)) (u.site i)

def controls :=
  txTags u d s i ++ wireTags ((u.state i).wire d s) ((u.state (i+1)).wire d s) ++
    if u.site i = .scan d then scanTags s (board u d i) ((u.state i).ports d) (scanRead (u.values i) d) else []

def expected :=
  controls u d s i ++ ownerTags a d (u.state i) (u.site i) (u.values i)

variable {g : Spec 8} {x y z : F} {k l : List Tag} {op : A}

def Local (g : Spec 8) (x y : F) (k : List Tag) :=
  ∃ fs, InFlight.Segment g x y fs ∧ (∀ f ∈ fs, LocalOp f.action) ∧
    (fs.flatMap fun f => tag f.action) = k

theorem Local.nil (g : Spec 8) (x : F) : Local g x x [] := ⟨[],.initial,by simp,rfl⟩

theorem Local.single (e : Step g x op y) (priv : LocalOp op) : Local g x y (tag op) := by
  refine ⟨_,Reuse.Trace.initial.append e,?_,?_⟩
  · simpa using priv
  · simp

theorem Local.join (h : Local g x y k) (t : Local g y z l) : Local g x z (k ++ l) := by
  obtain ⟨fs,p,left,atL⟩ := h
  obtain ⟨gs,r,right,atR⟩ := t
  refine ⟨_,InFlight.join p r,?_,?_⟩
  · intro f mem
    exact (List.mem_append.mp mem).elim (left f) (right f)
  · rw [List.flatMap_append,atL,atR]

theorem Local.keep (h : Local g x y k) : Preserves x y := by
  obtain ⟨_,p,_⟩ := h
  exact keepsMany p

theorem Local.reached (h : Local g x y k) (p : ForwardCredit.Reached g x) :
    ForwardCredit.Reached g y := by
  obtain ⟨_,e,_⟩ := h
  exact InFlight.reached p e

#assert_proof_axioms Local.join
end Q1.Progress.CreditBridge.Lift
