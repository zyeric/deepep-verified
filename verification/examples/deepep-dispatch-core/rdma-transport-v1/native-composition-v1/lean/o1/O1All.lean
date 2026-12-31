import O1Report

/-! One pass over all 16 endpoints of a channel. Keep original global
attempt indices. An offer to the peer is an idle transition. -/
namespace Q1.Progress.Output.All
open N9.ForwarderBatch (Event)

structure Entry where
  domain : D
  reader : R
  clock : Nat
  event : Event

def addressed : Site → Option (D × R)
  | .run d r | .waitCopy d r => some (d,r)
  | _ => none

def hereAt (a : Input) (x : World) (k : Site) (read : Values) (d : D) (r : R) :=
  (x.endp d r).event a d r (x.tails d) (k.port read d r)

def observeOne (a : Input) (x : World) (k : Site) (read : Values) (i : Nat) :=
  (addressed k).bind fun v => (hereAt a x k read v.1 v.2).map fun ev =>
    Entry.mk v.1 v.2 i ev

def select (d : D) (r : R) (e : Entry) :=
  if e.domain = d ∧ e.reader = r then stamp e.clock (some e.event) else none

theorem one (a : Input) (x : World) (k : Site) (read : Values) (i : Nat) (d : D) (r : R) :
    (observeOne a x k read i).bind (select d r) = stamp i (hereAt a x k read d r) := by
  cases k <;> try rfl
  case run e f =>
    by_cases t : e = d ∧ f = r
    · obtain ⟨rfl,rfl⟩ := t
      simp only [observeOne,addressed,Option.bind_some]
      cases hereAt a x (.run e f) read e f <;> simp [select,stamp]
    · have off : hereAt a x (.run e f) read d r = none := by
        simp [hereAt,Site.port,t,Endpoint.event]
      rw [off]
      simp [observeOne,addressed,Option.bind_map,Function.comp_def,select,t,stamp]
  case waitCopy e f =>
    by_cases t : e = d ∧ f = r
    · obtain ⟨rfl,rfl⟩ := t
      simp only [observeOne,addressed,Option.bind_some]
      cases hereAt a x (.waitCopy e f) read e f <;> simp [select,stamp]
    · have off : hereAt a x (.waitCopy e f) read d r = none := by
        simp [hereAt,Site.port,t,Endpoint.event]
      rw [off]
      simp [observeOne,addressed,Option.bind_map,Function.comp_def,select,t,stamp]
  case receive e f =>
    simp only [hereAt,Site.port]
    split <;> rfl
  case finishRead e f =>
    simp only [hereAt,Site.port]
    split <;> rfl


structure Observed where
  world : World
  trace : List Entry

def collect (a : Input) (offer : Nat → Attempt) (n : Nat) :=
  (List.range n).foldl (fun (y : Observed) i =>
    let o := offer i
    let x := y.world
    let read := x.values a o
    let recs := match observeOne a x o.site read i with
      | some e => e :: y.trace
      | none => y.trace
    let next := if o.site = .idle then x else Evaluate.advance a x o.site read
    ⟨next,recs⟩) ⟨World.initial a,[]⟩

def Observed.queue (y : Observed) (d : D) (r : R) : Snapshot :=
  ⟨y.world,y.trace.reverse.filterMap (select d r)⟩

variable {a : Input} {u : Run a}

private theorem appended (old : List Entry) (o : Option Entry) (d r) :
    (match o with | some e => e :: old | none => old).reverse.filterMap (select d r) =
      old.reverse.filterMap (select d r) ++ (o.bind (select d r)).toList := by
  cases o with
  | none => simp
  | some e =>
    rw [List.reverse_cons,List.filterMap_append]
    simp only [List.filterMap_cons,List.filterMap_nil,Option.bind_some]
    cases select d r e <;> rfl

theorem collected (cold : u.state 0 = World.initial a) (d r n) :
    (collect a u.offer n).world = u.state n ∧
    (collect a u.offer n).trace.reverse.filterMap (select d r) = log u d r n := by
  induction n with
  | zero => rw [cold]; exact ⟨rfl,rfl⟩
  | succ n ih =>
    unfold collect at ih ⊢
    rw [List.range_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,ih.1]
    constructor
    · have good := u.sound (n+1)
      rw [u.next] at good
      split
      · rename_i h
        exact Option.some.inj ((idle a (u.state n) (u.offer n) h).symm.trans (u.step n))
      · rw [u.next,← Evaluate.advance_eq good]
        rfl
    · rw [appended,one,ih.2,append]
      rfl

theorem queue_eq (cold : u.state 0 = World.initial a) (d r n) :
    (collect a u.offer n).queue d r = sample a d r u.offer n := by
  obtain ⟨w,t⟩ := collected cold d r n
  rw [Observed.queue,w,t,sample_eq cold]

#assert_proof_axioms queue_eq
end Q1.Progress.Output.All
