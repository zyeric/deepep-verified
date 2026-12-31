import SiteLink
set_option maxRecDepth 4096

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace PC
open CommVerify Image

-- PTX uses decoded instruction indices. SASS uses per-symbol byte PCs.
structure Table where
  hdr : Nat
  x : Nat
  idx : Nat
  wt : Nat
  wait : Nat
  join : Nat
  credit : Nat
  finalHead : Nat
  branches : List (Nat × Nat)
  hdrPC : Nat
  xPC : Nat
  idxPC : Nat
  wtPC : Nat
  putPC : Nat
  fetchPC : Nat
  packLoad : List Nat
  packStore : List Nat

def Table.ptx (t : Table) : Use → Nat
  | .header .. => t.hdr
  | .x .. => t.x
  | .idx .. => t.idx
  | .wt .. => t.wt

def Table.sm (t : Table) : Use → Nat
  | .header .. => t.hdrPC
  | .x .. => t.xPC
  | .idx .. => t.idxPC
  | .wt .. => t.wtPC

def Valid (t : Table) := t.hdr < t.x ∧ t.x < t.idx ∧ t.idx < t.wt ∧
  t.wt < t.wait ∧ t.wait < t.join ∧ t.join < t.credit ∧ t.join < t.finalHead ∧
  (∀ b ∈ t.branches, t.hdr ≤ b.1 ∧ b.1 < t.wait ∧ t.hdr ≤ b.2 ∧ b.2 ≤ t.wait) ∧
  [t.hdrPC,t.xPC,t.idxPC,t.wtPC,t.putPC,t.fetchPC].Nodup ∧
  t.packLoad.length = 7 ∧ t.packStore.length = 7
instance (t : Table) : Decidable (Valid t) := by unfold Valid; infer_instance

-- Include even fallthroughs of unconditional branches in this overapproximation.
def avoid (t : Table) (cut i j : Nat) := i ≠ cut ∧ (j = i+1 ∨ (i,j) ∈ t.branches)

theorem passes {t : Table} (h : Valid t) (v : Use) (cut out : Nat)
    (which : cut = t.wait ∨ cut = t.join) (leave : out = t.credit ∨ out = t.finalHead) :
    ¬Reachable (avoid t cut) (t.ptx v) out := by
  obtain ⟨_,_,_,_,_,_,_,jumps,_⟩ := h
  intro path
  have bound := path.invariant (inv:=fun i => t.hdr ≤ i ∧ i ≤ cut)
    (by cases v <;> simp only [Table.ptx] <;> omega) (by
      rintro i j ⟨_,rfl|edge⟩ inside
      · omega
      · have := jumps _ edge
        dsimp at this;omega)
  omega

variable {U B : Type} {P : Program U B Nat} {X : Execution U Nat}
  {a : Arena P} {m : Counters a X} {r : Image.Reader a m} {t : Table}

-- Obligations on the instruction issuing each projected effect. Neither
-- PC nor an equal-valued result identifies a dynamic instance by itself.
structure Binding (t : Table) (r : Image.Reader a m) where
  ptx : U → Nat
  sm : U → Nat
  lane : U → Nat
  get : ∀ j, j < 128 → ∀ v, let u := r.load j v; ptx u = t.ptx v ∧ sm u = t.sm v ∧ lane u = v.lane.val
  putAt : ∀ j, j < 128 → ∀ c, sm (a.write (put j c)) = t.putPC
  ack : ∀ k, k < 64 → ptx (a.write (pay k)) = if k = 63 then t.finalHead else t.credit

theorem mapped (valid : Valid t) (ok : Consistent P X) (d : Inventory r) (b : Binding t r)
    (j : Nat) (hj : j < 128) (w : U) (read : d.real j w) :
    ∃ v : Use, b.sm w = t.sm v ∧ b.lane w = v.lane.val ∧
      b.sm (X.readsFrom w) = t.putPC ∧ Exact P X w (a.write (put j v.col)) ∧
      (∀ cut, cut = t.wait ∨ cut = t.join →
        ¬Reachable (avoid t cut) (b.ptx w) (b.ptx (a.write (pay (j/2))))) ∧
      P.access (a.write (pay (j/2))) = .write ∧ P.address (a.write (pay (j/2))) = a.loc head ∧
      X.cause w (a.write (pay (j/2))) ∧
      ∀ i, j < i → j%4 = i%4 → i < 128 → ∀ c, X.cause w (a.write (put i c)) := by
  obtain ⟨v,rfl⟩ := (d.iffUse j hj w).mp read
  obtain ⟨ptx,sm,lane⟩ := b.get j hj v
  have rf := r.current ok j hj v
  obtain ⟨typed,_,addr⟩ := m.payAt (j/2) (by omega)
  refine ⟨v,sm,lane,by rw [rf.1,b.putAt j hj],rf,?_,typed,addr,
    r.retire ok _ hj v _ (by omega) (by omega),fun i lt eq hi => r.protect ok _ i lt eq hi v⟩
  intro cut which
  rw [ptx,b.ack _ (by omega)]
  apply passes valid v cut _ which
  split <;> simp

structure Source (b : Binding t r) (o : Origin.Context P X) where
  pack : ∀ s q, q < 64 → ∀ k i, b.sm (o.load s q k) ∈ t.packLoad ∧
    b.lane (o.load s q k) = Origin.packLane s q k ∧
    b.sm (Origin.atSender o.layout s k i q) ∈ t.packStore
  tx : ∀ s q, q < 64 → ∀ k i, b.sm (o.fetch s q (Origin.weight k i)) = t.fetchPC

theorem weightPath {o : Origin.Context P X} {k : Fin 4} (b : Binding t r)
    (s : Source b o) (link : Image.Bridge o r k) (j : Fin stream.length) (i : Fin 4) :
    let z := itemAt j
    let u := o.fetch z.1 z.2 (Origin.weight k i)
    let v := r.load j (.wt k)
    b.sm (o.load z.1 z.2 k) ∈ t.packLoad ∧ b.lane (o.load z.1 z.2 k) = Origin.packLane z.1 z.2 k ∧
    b.sm (Origin.atSender o.layout z.1 k i z.2) ∈ t.packStore ∧
    b.sm u = t.fetchPC ∧ X.cause u (notified o j) ∧
    b.sm (X.readsFrom v) = t.putPC ∧ b.sm v = t.wtPC ∧
    X.readValue v = ((fieldsAt j).slot k).aw := by
  have h := (picks j).1
  obtain ⟨get,lane,send⟩ := s.pack _ _ h k i
  obtain ⟨_,_,rf,_,value,_⟩ := chain link j
  exact ⟨get,lane,send,s.tx _ _ h k i,(transaction o _ (bound j) k i).2.1,
    (congrArg b.sm rf.1).trans (b.putAt _ (bound j) _),(b.get _ (bound j) _).2.1,value⟩

#assert_proof_axioms mapped
#assert_proof_axioms weightPath
end PC
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
