import O1Path

/-! Before the first mask inspection, a prefix containing this ticket had
already landed, from an actual earlier submit on this same source queue. -/
namespace Q1.Progress.Output
open N9.ForwarderBatch (State Step BatchBounds reached_invariant)
open Extra.Fifo (Cross once submitted landed At)
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S} {q j b i k p l f : Nat}

structure WirePath (u : Run a) (d : D) (s : S) (q send land : Nat) : Prop where
  sent : At (submitted u d s) send (landed u d s (land+1))
  transmit : u.site send = .submit d s
  earlier : send < land
  delivery : Cross (landed u d s) land q
  arrive : u.site land = .deliver d s

theorem WirePath.unique {m n m' n'} (x : WirePath u d s q m n)
    (y : WirePath u d s q m' n') : m = m' ∧ n = n' := by
  have e := once (fun _ _ le => ((u.grows le).link d s).published) x.delivery y.delivery
  subst n'
  exact ⟨Extra.Fifo.unique (fun _ _ le => ((u.grows le).link d s).sent) x.sent y.sent,rfl⟩

theorem beforeInspect {mask slot} (inspect : u.event d r b = some (.inspect s q slot mask)) :
    q < landed u d s b := by
  have h {x y : State} (run : N9.ForwarderBatch.Reached (a.cfg d r) x)
      (step : Step (a.cfg d r) x (.inspect s q slot mask) y) : q < x.rdmaTail s := by
    cases step with
    | @inspect batch phase lt =>
      have bounds : BatchBounds x batch 0 := by
        simpa [State.batchBounds,phase] using (reached_invariant run).bounds
      exact Nat.lt_of_lt_of_le lt bounds.fromTail
  have e := (u.sound b).endp d r
  exact Nat.lt_of_lt_of_le (h e.reached (u.emitted inspect)) (e.within s)

theorem Path.transport (cold : u.state 0 = World.initial a) (x : Path u d r s q j b i k p l f) :
    ∃ send land, land < b ∧ WirePath u d s q send land := by
  have start : landed u d s 0 = 0 := by rw [landed,cold]; rfl
  obtain ⟨land,lt,hit⟩ := Extra.Fifo.find start (beforeInspect x.inspect)
  obtain ⟨site,send,earlier,atSend,tx,_⟩ := Extra.Fifo.source u d s cold
    (show At (landed u d s) land (landed u d s (land+1)) from
      ⟨Nat.lt_of_le_of_lt hit.1 hit.2,rfl⟩)
  exact ⟨send,land,lt,atSend,tx,earlier,hit,site⟩

#assert_proof_axioms Path.transport
#assert_proof_axioms WirePath.unique

theorem WirePath.ready {m n} (h : WirePath u d s q m n) : q < (u.state (m+1)).ready d s := by
  have high := Nat.lt_of_lt_of_eq h.delivery.2 h.sent.2.symm
  exact Nat.lt_of_lt_of_le high ((u.valid (m+1)).links d s).submitted

#assert_proof_axioms WirePath.ready

end Q1.Progress.Output
