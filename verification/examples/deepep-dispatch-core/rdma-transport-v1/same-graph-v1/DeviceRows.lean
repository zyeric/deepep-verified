import PhaseLedger

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Device
open CommVerify.EventGraph

/-- The probe reads two SourceMeta words after the inbound wait. The first
four fields after the source are the source-local ticket, the warp's hit
ordinal across both sources, and the phase register before/after the wait.
These observations do not reveal a hardware barrier's internal generation. -/
structure Hit where
  src : Fin 2
  ticket : Nat
  ordinal : Nat
  prior : Nat
  post : Nat
  sharedSource : Nat
  sharedBits : Nat

abbrev Rows := List (List Hit)

def route (left right : List Ranges) (s : Fin 2) (r : Peer) : Offers :=
  peerRanges (if s.val = 0 then left else right) r

def log (rows : Rows) (r : Peer) := rows[r.val]?.getD []

def jobs (rows : Rows) (r : Peer) :=
  (log rows r).map fun x => (x.src, x.ticket)

def recorded (r : Peer) (x : Hit) (g : Nat) :=
  x.ordinal = g ∧ x.prior = g % 2 ∧ x.post = (g+1) % 2 ∧
  x.sharedSource = x.src.val ∧ x.sharedBits.testBit r.val = true

instance (r : Peer) (x : Hit) (g : Nat) : Decidable (recorded r x g) := by
  unfold recorded; infer_instance

def routed (bits : List Bool) := (bits.zipIdx.filter Prod.fst).map Prod.snd

def selected (s : Fin 2) (js : List (Fin 2 × Nat)) :=
  (js.filter fun z => z.1 == s).map Prod.snd

/-- Finite input to kernel reduction. The bit index is recovered *after*
the real stop-at-two traversal drops any unexecuted offer suffix. -/
def FitsRows (left right : List Ranges) (rows : Rows) :=
  rows.length = 8 ∧ ∀ r : Peer,
    (∀ s : Fin 2, routed (traces (route left right s r) 0).flatten = selected s (jobs rows r)) ∧
    ∀ z ∈ (log rows r).zipIdx, recorded r z.1 z.2

instance (left right : List Ranges) (rows : Rows) :
    Decidable (FitsRows left right rows) := by unfold FitsRows; infer_instance

theorem routed_iff (bits : List Bool) (q : Nat) :
    q ∈ routed bits ↔ bits[q]? = some true := by
  simp only [routed,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨b,i⟩,⟨mem,hb⟩,eq⟩
    change i = q at eq
    subst i
    obtain ⟨_,lt,val⟩ := List.mem_zipIdx mem
    simp at lt val
    simp [List.getElem?_eq_getElem lt, ← val, show b = true from hb]
  · intro ok
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp ok
    refine ⟨(true,q),⟨?_,rfl⟩,rfl⟩
    exact List.mem_iff_getElem?.mpr ⟨q, by
      rw [List.getElem?_eq_getElem (by simpa), List.getElem_zipIdx]
      simp [eq]⟩

theorem selected_iff (s : Fin 2) (js : List (Fin 2 × Nat)) (q : Nat) :
    q ∈ selected s js ↔ (s,q) ∈ js := by
  simp only [selected,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨u,k⟩,⟨h,rfl⟩,rfl⟩
    exact h
  · exact fun h => ⟨(s,q),⟨h,rfl⟩,rfl⟩

/-- Exactly the three job obligations of Ledger, followed by the
per-ordinal phase and metadata check on the corresponding physical row. -/
structure Checked (left right : List Ranges) (rows : Rows) : Prop where
  covered : ∀ s r q, (traces (route left right s r) 0).flatten[q]? = some true ↔
    (s,q) ∈ jobs rows r
  unique : ∀ r, (jobs rows r).Nodup
  ordered : ∀ r, (jobs rows r).Pairwise (fun x y => x.1 = y.1 → x.2 < y.2)
  matched : ∀ r (g : Fin (log rows r).length),
    (jobs rows r)[g.val]? = some ((log rows r)[g].src,(log rows r)[g].ticket) ∧
    recorded r (log rows r)[g] g.val

-- Index projection preserves strict order, so comparing each source's
-- complete ticket list suffices. Avoid quadratic reduction on long bursts.
theorem increasing (bits : List Bool) : (routed bits).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.filter
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp [List.getElem_zipIdx,lt]

theorem verify {left right : List Ranges} {rows : Rows}
    (ok : FitsRows left right rows) : Checked left right rows := by
  have order : ∀ r, (jobs rows r).Pairwise (fun x y => x.1 = y.1 → x.2 < y.2) := by
    intro r
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt same
    have selectedOrder : (selected (jobs rows r)[i].1 (jobs rows r)).Pairwise (· < ·) := by
      rw [← (ok.2 r).1]
      exact increasing _
    have h := List.pairwise_filter.mp (List.pairwise_map.mp selectedOrder)
    exact List.pairwise_iff_getElem.mp h i j hi hj lt (by simp) (by simp [same])
  refine ⟨?_, ?_, order, ?_⟩
  · intro s r q
    rw [← routed_iff, (ok.2 r).1 s, selected_iff]
  · intro r
    apply List.Pairwise.imp _ (order r)
    intro x y lt eq
    subst y
    exact Nat.lt_irrefl _ (lt rfl)
  · intro r g
    constructor
    · simp [jobs]
    · apply (ok.2 r).2 ((log rows r)[g],g.val)
      exact List.mem_iff_getElem?.mpr ⟨g.val, by
        rw [List.getElem?_eq_getElem (by simp),List.getElem_zipIdx]
        simp⟩

/-- Connecting a measured order to any ledger with that input does not
infer its notify/resume edges. Those still require an execution mapping. -/
theorem generation {left right : List Ranges} {rows : Rows} (ok : Checked left right rows)
    {E : Type} {e : Execution E Nat} {atPC : Fin 2 → Peer → Lane → Nat → E}
    (L : Ledger e (route left right) atPC) (same : L.jobs = jobs rows)
    (r : Peer) (g : Fin (log rows r).length) :
    let x := (log rows r)[g]
    L.generation x.src r x.ticket = x.ordinal ∧
    L.observed x.src r x.ticket = x.ordinal ∧ recorded r x g.val := by
  obtain ⟨pos,read⟩ := ok.matched r g
  rw [← same] at pos
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp pos
  have hg := L.indexed r ⟨g.val,lt⟩
  dsimp at hg ⊢
  rw [eq] at hg
  exact ⟨hg.1.trans read.1.symm,hg.2.trans read.1.symm,read⟩

#assert_proof_axioms verify
#assert_proof_axioms generation
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Device
