import DispatchEndpoint

namespace N9.Handoff.Feed
open JointReceiver JointSender.Composition
open N9.ReceiverClosure N9.ReceiverLanes

abbrev lane (s : State) (d : Fin 2) (r : Fin 8) := s.delivery.joint.lanes d r
abbrev pipe (s : State) (d : Fin 2) (r : Fin 8) := (lane s d r).forwarder.pipe

variable {s : State} {d : Fin 2} {r : Fin 8}

/-- Pull and store capture logs survive slot reuse. Only the live suffix
can also be recovered from the current four physical cells. -/
theorem history (reach : Reached s) {q : Nat} (pub : q < (pipe s d r).published) :
    ∃ img, (selected s d r)[q]? = some img ∧
      (pipe s d r).pullData[q]? = some (some img) ∧
      (pipe s d r).storeData[q]? = some (some img) ∧
      ((lane s d r).receiver.head ≤ q →
        (lane s d r).forwarder.cells[q % 4]?.getD none = some img) := by
  have f := ((State.reachable_sound reach).1.delivery.joint.lanes d r).forwarder
  obtain ⟨_,_,_,_,_,_,_,_,written,full,_,tail⟩ := f.shape
  have lt := Nat.lt_of_lt_of_le pub (Nat.le_trans tail (Nat.le_trans full written))
  obtain ⟨_,issued,observed,staged,pulled,_,_,_,_,_,_,_⟩ := f.shape
  have pl := Nat.lt_of_lt_of_le lt (Nat.le_trans issued (Nat.le_trans observed (Nat.le_trans staged pulled)))
  obtain ⟨_,a,b,_,c,_,cell⟩ := f.peerLive
  have bound : q < (selected s d r).length := Nat.lt_of_lt_of_le pub (Nat.le_trans a (Nat.le_trans b c))
  let img := (selected s d r)[q]
  have atQ : (selected s d r)[q]? = some img := List.getElem?_eq_some_iff.mpr ⟨bound,rfl⟩
  refine ⟨img,atQ,(f.payload.1 q pl).trans (congrArg some atQ),
    (f.payload.2.1 q lt).trans (congrArg some atQ),?_⟩
  intro lo
  have live := (cell q lo (Nat.lt_of_lt_of_le pub a)).trans atQ
  exact live

def serialize (src : Source) (data : Option (Option Image)) (b : Nat) :=
  match data with
  | some (some img) => encode src img b
  | _ => 0

-- Encode exactly the forwarder's captured staging bytes. This interface
-- never mentions the expected image, source order, receiver read or row.
structure Projection (src : Source) (s : State) (d : Fin 2) (r : Fin 8) where
  p : Graph
  x : Observation
  run : Run
  path : Path p x run
  limit : run.t.limit ≤ (pipe s d r).published
  wire : ∀ q, q < run.used → ∀ b : ReceiverLanes.Byte,
    run.value q (widen b) = serialize src (pipe s d r).storeData[q]? b.val

def project {src : Source} (reach : Reached s) (v : Projection src s d r) :
    Queue src (selected s d r) where
  p := v.p
  x := v.x
  d := v.run
  path := v.path
  issued := by
    have f := ((State.reachable_sound reach).1.delivery.joint.lanes d r).forwarder
    obtain ⟨_,a,b,_,c,_,_⟩ := f.peerLive
    exact Nat.le_trans v.limit (Nat.le_trans a (Nat.le_trans b c))
  bind := by
    intro q img found b
    have used := List.getElem?_eq_some_iff.mp found |>.choose
    rw [List.length_take] at used
    have live := (Nat.lt_min.mp used).1
    have len : v.run.used ≤ v.run.t.limit := by
      cases v.path with
      | original h _ _ => exact h.layout.length
      | reference f _ _ _ => exact f.layout.length
    obtain ⟨record,atQ,_,store,_⟩ := history reach (Nat.lt_of_lt_of_le live (Nat.le_trans len v.limit))
    rw [List.getElem?_take_of_lt live,atQ] at found
    cases found
    rw [v.wire q live b,store]
    rfl

-- Each accepted endpoint really admits projections with these counters.
-- This is an existence proof using the serialized queue witnesses.
theorem existsProjection (reach : Reached s) (ok : EndPoint.Accept s)
    (src : Source) (d : Fin 2) (r : Fin 8) :
    ∃ v : Projection src s d r, v.run.used = (lane s d r).receiver.lastReads.length := by
  have len := drained reach (ok.2 d r).1
  have size := len.trans (Joint.total d r)
  obtain ⟨a,used,limit⟩ := Witness.compatible src d r _ len true
  have bound : a.d.t.limit = (pipe s d r).published :=
    limit.trans (size.trans (ok.2 d r).2.2.1.symm)
  refine ⟨⟨a.p,a.x,a.d,a.path,Nat.le_of_eq bound,?_⟩,
    used.trans (size.trans (ok.2 d r).2.2.2.2.1.symm)⟩
  intro q live b
  have pub := Nat.lt_of_lt_of_eq live ((used.trans limit.symm).trans bound)
  obtain ⟨img,atQ,_,store,_⟩ := history reach pub
  rw [store]
  exact a.bind q img (by rw [used,List.take_length]; exact atQ) b

theorem dispatch {src : Source} (reach : Reached s)
    (feed : ∀ d r, Projection src s d r)
    (ok : EndPoint.Accept s)
    (consumed : ∀ d r, (feed d r).run.used = (lane s d r).receiver.lastReads.length)
    (out : Joint.Snapshot)
    (join : ∀ d r, Queue.Observed (out d r) ((project reach (feed d r)).stores d r)) :
    ∀ d r, (((project reach (feed d r)).stores d r).map Prod.fst).Nodup ∧
      Queue.Result src d r (out d r) := by
  apply normalDispatch reach src (fun d r => project reach (feed d r))
    (fun d r => (ok.2 d r).1) _ out join
  intro d r
  exact (consumed d r).trans ((ok.2 d r).2.2.2.2.1.trans
    ((drained reach (ok.2 d r).1).trans (Joint.total d r)).symm)

#assert_proof_axioms history
#assert_proof_axioms project
#assert_proof_axioms existsProjection
#assert_proof_axioms dispatch
end N9.Handoff.Feed
