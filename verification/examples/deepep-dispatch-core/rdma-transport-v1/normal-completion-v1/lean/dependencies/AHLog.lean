import AHMeasureClient

/-! Sparse observations of actual offers, for inspection. Repeated
unproductive polls are omitted from the printed summary. The proof of
the trace identity uses all choices, including the unproductive ones. -/
namespace Q1.Progress.CreditBridge.Lift.Measure
open N9.CoordinatorWindow.Projected (activeLane)

structure Event where
  clock : Nat
  channel : D
  destination : D
  source : Option S
  kind : String
  tags : List Nat

def detail (a : Input) (i : Nat) (c : D) (o : Attempt) (x y : World) : List Event :=
  let read := x.values a o
  let send (d : D) (s : S) (kind : String) (tags : List Nat) : List Event :=
    [⟨i,c,d,some s,kind,tags⟩]
  let out (d : D) (kind : String) (tags : List Nat) : List Event :=
    [⟨i,c,d,none,kind,tags⟩]
  match o.site with
  | .start s t => (List.finRange 2).flatMap fun d =>
    let polls := x.asks a (activeLane d) o.site = some (.credit d s)
    let value := read (.credit d s) (activeLane d)
    let start := !(x.tx s).packed t && (y.tx s).packed t
    if start || decide polls then
      let j := a.ticket d s t
      let pos := [j,t,(Input.warp t).val,a.first s+t]
      (if polls ∧ j < value+4 then send d s "credit" (value :: pos) else []) ++
        (if start ∧ t ∈ a.tokens d s then send d s "pack" (pos ++ [(y.tx s).cache d (Input.warp t)]) else [])
    else []
  | .mark s t d =>
    let p := (x.tx s).lane d
    let q := (y.tx s).lane d
    if p.held = none ∧ q.held.isSome then send d s "lock" [q.held.getD 0,t]
    else if p.held.isSome ∧ q.held = none then
      send d s "mark" [p.held.getD 0,t,p.board.ready,q.board.ready]
    else []
  | .submit d s =>
    if (x.wire d s).sent < (y.wire d s).sent then send d s "send" [(y.wire d s).sent] else []
  | .deliver d s =>
    if (x.wire d s).published < (y.wire d s).published then send d s "publish" [(y.wire d s).published] else []
  | .apply d s =>
    if (x.wire d s).applied < (y.wire d s).applied then send d s "apply" [(y.wire d s).applied] else []
  | .scan d =>
    let b := x.scan d
    let f := y.scan d
    if b.exited then [] else if h : b.cursor < 8 then
      let r : R := ⟨b.cursor,h⟩
      (List.finRange 2).flatMap fun s =>
        match x.asks a (activeLane s) o.site with
        | some (.retired _ _) =>
          if read (.retired d r) (activeLane s) ≠ 0 then send d s "retired" [r.val,a.total d s] else []
        | some (.report ..) => send d s "head" [r.val,read (.report d r s) (activeLane s)]
        | _ => []
    else (List.finRange 2).flatMap fun s =>
      send d s (if f.exited then "exit" else if b.issued s < f.issued s then "issue" else "close")
        [b.issued s,f.issued s]
  | .run d r | .waitCopy d r =>
    match (x.endp d r).event a d r (x.tails d) (o.site.port read d r) with
    | some (.inspect s j slot mask) => send d s "inspect" [r.val,j,slot,mask]
    | some (.copyToNvl s j slot) => send d s "copy" [r.val,j,slot]
    | some (.fullWait s j) => send d s "wait" [r.val,j]
    | some (.skip s j) => send d s "skip" [r.val,j]
    | some (.batchStore key k) => send d key.column "report" [r.val,k]
    | some (.publishNvl k) => out d "post" [r.val,k]
    | some (.retire _) => out d "stop" [r.val]
    | _ => []
  | .receive d r =>
    if (x.endp d r).copying = none ∧ (y.endp d r).copying.isSome then
      out d "reserve" [r.val,(y.endp d r).copying.getD 0] else []
  | .finishRead d r =>
    if (x.ports d r).head < (y.ports d r).head then out d "return" [r.val,(y.ports d r).head] else []
  | .idle => []

def events (l : Launch) : Observe (List Event) := fun acc i k x y =>
  let c := k.channel
  (detail (l.slice c) i c k.offer (x c) (y c)).reverse ++ acc

def log (l : Launch) (fuel : Nat) := run l (events l) [] fuel

theorem log_eq (l : Launch) (fuel : Nat) :
    let x := log l fuel
    let v := Pair.client l
    x.world = v.state x.clock ∧
      x.log.reverse = (List.range x.clock).flatMap (fun i =>
        let k := v.offer i
        let c := k.channel
        detail (l.slice c) i c k.offer (v.state i c) (v.state (i+1) c)) := by
  intro x v
  have ok : AsOf v (events l) [] x := (client l (events l) [] fuel).1
  refine ⟨ok.1,?_⟩
  rw [ok.2.1]
  generalize x.clock = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.flatMap_append,List.flatMap_singleton]
    simp only [List.foldl_cons,List.foldl_nil,events,List.reverse_append,List.reverse_reverse] at ih ⊢
    rw [ih]

#assert_proof_axioms log_eq
end Q1.Progress.CreditBridge.Lift.Measure
