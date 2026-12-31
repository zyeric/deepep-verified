import PackWord

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}


open Prehead
namespace Pack
variable {m : Group} {xs : List Entry} {ops : Entry → Prehead.Scan}
  {f : Forward m p e} {back t : Return m xs p e} {x : Run f back ops}

-- Up to the coordinator's acquire the processed-tail protocol is common.
structure Relay (p : Program E A Nat) (e : Execution E Nat) (q : Nat) (src dst : E) where
  sample : E
  window : LocalReady p e q src sample
  read : E
  distribute : Crossing p e sample read
  access : p.access read = .read
  addr : p.address read = p.address src
  copy : p.programOrder read dst
  value : p.writeValue dst = e.readValue read

structure Stage (x : Run f back ops) (t : Return m xs p e) where
  buf : Return m xs p e
  issue : buf.issue = back.issue
  poll : buf.poll = back.poll
  credit : buf.credit = back.credit
  typed : ∀ q, q < m.count → p.access (buf.replace q) = .write ∧ ¬p.initializes (buf.replace q)
  owners : ∀ q, q < m.count → ∀ w, p.access w = .write →
    p.address w = p.address (buf.replace q) → p.initializes w ∨
      ∃ i, i < m.count ∧ i%4 = q%4 ∧ w = buf.replace i
  leg : ∀ q, q < m.count → Relay p e q (buf.replace q) (t.replace q)

namespace Stage
variable (d : Stage x t) (c : Cell x t)

def shared : Shared p e f d.buf ops where
  cell := x.shared.cell
  load := x.shared.load
  reads := by intro a ha r; rw [d.issue]; exact x.shared.reads a ha r
  writers := x.shared.writers
  release := x.shared.release
  cta := x.shared.cta

theorem protectedStage : Protected d.buf f :=
  FullJoin.close f d.buf d.shared x.ok x.small x.valid x.folded x.room

theorem visible (q : Nat) (h : q < m.count) :
    e.cause (d.buf.replace q) (d.leg q h).read :=
  x.ok.causeTrans ((d.leg q h).window.before x.ok) ((d.leg q h).distribute.ordered x.ok)

include c
theorem returned (q : Nat) (h : q < m.count) (j : Nat) (lt : q < j)
    (same : q%4 = j%4) (hj : j < m.count) :
    e.cause (d.leg q h).read (d.buf.replace j) := by
  have edge := d.protectedStage 0 0 q ⟨j,by rwa [x.size]⟩ lt same
    (inspectAt f 0 q) (.inl ⟨h,rfl⟩)
  exact x.ok.causeTrans (x.ok.programOrderCausal (d.leg q h).copy)
    (x.ok.causeTrans (c.inspectAfter 0 q h) edge.1)

theorem current (q : Nat) (h : q < m.count) :
    Exact p e (d.leg q h).read (d.buf.replace q) := by
  let v : Versions m.count 4 p := ⟨d.buf.replace,d.typed,d.owners⟩
  have rd := (d.leg q h).access
  have rf := x.ok.readsFromUnique rd (d.visible q h)
    (v.classify x.ok q h (d.leg q h).addr (fun i lt same =>
      x.ok.causeTrans (d.visible i (Nat.lt_trans lt h))
        (d.returned c i (Nat.lt_trans lt h) q lt same h)) (d.returned c q h))
  exact ⟨rf,(x.ok.valueAgreement rd).trans (congrArg p.writeValue rf)⟩
end Stage

inductive Path (x : Run f back ops) (t : Return m xs p e) where
  | direct
  | peer (d : Stage x t)

def Path.put : Path x t → Nat → E
  | .direct => t.replace
  | .peer d => d.buf.replace

theorem Path.arrival (a : Path x t) (c : Cell x t) (q : Nat) (h : q < m.count) :
    p.writeValue (t.replace q) = p.writeValue (a.put q) := by
  cases a with
  | direct => rfl
  | peer d => exact (d.leg q h).value.trans (d.current c q h).2

#assert_proof_axioms Stage.returned
#assert_proof_axioms Stage.current
#assert_proof_axioms Path.arrival
end Pack
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
