import Origin
import SiteLast
set_option maxRecDepth 4096

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Image
variable {U B : Type} {P : Program U B Nat} {X : Execution U Nat}
  {a : Arena P} {m : Counters a X}

def notified (o : Origin.Context P X) (j : Nat) :=
  let f := (o.channel (itemAt j).1).forward
  f.tx 7 (f.generation 7 (itemAt j).2)

def resumed (o : Origin.Context P X) (j : Nat) :=
  (o.channel (itemAt j).1).forward.atPC 7 0 (4*(itemAt j).2+3)

theorem transaction (o : Origin.Context P X) (j : Nat) (h : j < 128) (k i : Fin 4) :
    let z := itemAt j
    let f := (o.channel z.1).forward
    f.observed 7 z.2 = f.generation 7 z.2 ∧
    X.cause (o.fetch z.1 z.2 (Origin.weight k i)) (notified o j) ∧
    X.cause (notified o j) (resumed o j) := by
  let f := (o.channel (itemAt j).1).forward
  have valid : (itemAt j).2 < 64 := (picks ⟨j,by rwa [size]⟩).1
  obtain ⟨hit,edge⟩ := f.serviced _ _ _ (o.actual _ _ valid k i).1
  obtain ⟨lt,prev,same,after⟩ := f.waited _ _ hit
  have eq : f.observed 7 (itemAt j).2 = f.generation 7 (itemAt j).2 := by omega
  rw [eq] at after
  exact ⟨eq,edge,after⟩

#assert_proof_axioms transaction

-- Service is a word view of the *same* inbound TMA whose four source
-- byte effects are recorded in Origin. No premise on the value it gets.
structure Bridge (o : Origin.Context P X) (r : Reader a m) (k : Fin 4) where
  service : Nat → U
  viewed : ∀ j, j < 128 → X.readValue (service j) =
    decode (fun i => X.readValue (o.fetch (itemAt j).1 (itemAt j).2 (Origin.weight k i)))
  group : GroupEnd P X
  wait : group.wait = r.drain
  tile : Tile 128 P X group service (notified o) (resumed o) (fun j => a.write (put j (Use.wt k).col))

variable {r : Reader a m} {o : Origin.Context P X} {k : Fin 4}

theorem chain (b : Bridge o r k) (j : Fin stream.length) :
    let s := (itemAt j).1
    let q := (itemAt j).2
    let w := a.write (put j (Use.wt k).col)
    let u := r.load j (.wt k)
    (∀ i, X.readsFrom (o.fetch s q (Origin.weight k i)) = o.rdma s q (Origin.weight k i)) ∧
    X.cause w (r.drain j) ∧ Exact P X u w ∧
    X.readValue u = (src s q k).2 ∧ X.readValue u = ((fieldsAt j).slot k).aw ∧
    (∀ i, j.val < i → j.val%4 = i%4 → i < 128 → ∀ c, X.cause u (a.write (put i c))) := by
  have ok := (o.channel (itemAt j).1).ok
  have h := bound j
  have valid := (picks j).1
  obtain ⟨_,relay,done⟩ := b.tile.relay ok (fun i hi => (transaction o i hi k 0).2.2) j h
  rw [b.wait] at done
  have exactRead := r.current ok j h (.wt k)
  have value := exactRead.2.trans (relay.trans ((b.viewed j h).trans (o.word _ _ valid k)))
  exact ⟨fun i => (o.delivered _ _ valid k i).1.1,done,exactRead,value,
    value.trans (Prod.mk.inj (Site.compare j k).1).2.symm,
    fun i lt same hi => r.protect ok j i lt same hi _⟩

#assert_proof_axioms chain
end Image
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
