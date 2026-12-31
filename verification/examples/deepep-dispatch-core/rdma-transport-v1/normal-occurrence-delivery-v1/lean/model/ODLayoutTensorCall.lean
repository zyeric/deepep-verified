import ODLayoutTensor
import ODLayoutOriginal

/-!
A concrete factory starting at typed source tensors. The user of this
constructor provides no SharedInput, masks, read lists or trace. Padding
bytes and the abstract lag remain independent caller choices.
-/
namespace Q1.OccurrenceDelivery.LayoutSource.Tensor
open Q1.Progress (Launch)
open Q1.Progress.Output.DLayout (SharedInput)

abbrev Padding := Fin 2 → Src → Nat → CommVerify.DeepEP.Normal.Chain.Row

structure Guards (E : Nat) : Prop where
  positive : 0 < E
  divisible : E % 16 = 0
  notify : E/16 ≤ 64

theorem Guards.small {E : Nat} (h : Guards E) : E ≤ 2147483648 := by
  have w := h.notify
  omega

def app (a : Arrays) (E : Nat) (lag : Fin 3) : Launch :=
  Channel.build (batch a) (raw a) E lag

variable {a : Arrays} {E : Nat}

def supply (h : Guards E) (ok : Domain a E) (lag : Fin 3) (pad : Padding) :
    SharedInput (app a E lag) where
  data := data a
  hidden s t _ j hj := by
    rw [hidden_eq a s t j hj]
    exact (a.hidden _ _).isLt
  top s t live k hk := by
    let j : Pos := ⟨k,hk⟩
    change (N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Pack.admissible
      (data a s t (1544+j.val))) ∧ data a s t (1548+j.val) < 4294967296
    rw [id_eq,weight_eq]
    exact legal h.small ok (s,t) live j
  lo d r := (8*d.val+r.val)*(E/16)
  experts _ _ := E/16
  pad := pad

theorem restored (h : Guards E) (ok : Domain a E) (lag : Fin 3) (pad : Padding) :
    Model.batch (supply h ok lag pad) = batch a := by
  have ids : (fun (p : Tok) (k : Pos) => data a p.1 p.2 (1544+k.val)) = (batch a).idx :=
    funext fun p => funext fun k => id_eq a p.1 p.2 k
  have weights : (fun (p : Tok) (k : Pos) => data a p.1 p.2 (1548+k.val)) = (batch a).weightBits :=
    funext fun p => funext fun k => weight_eq a p.1 p.2 k
  change Batch.mk (batch a).length
    (fun p k => data a p.1 p.2 (1544+k.val)) (fun p k => data a p.1 p.2 (1548+k.val)) = _
  rw [ids,weights]

theorem bound (h : Guards E) (ok : Domain a E) (lag : Fin 3) (pad : Padding) :
    Original.Bound (supply h ok lag pad) (raw a) E := by
  rw [Original.Bound,restored]
  exact (Channel.built (same a) E lag).1

theorem shape (a : Arrays) (E : Nat) (lag : Fin 3) :
    Channel.Split (app a E lag) :=
  (Channel.built (same a) E lag).2

theorem generated (h : Guards E) (ok : Domain a E) (lag : Fin 3) (pad : Padding) :
    Generated (supply h ok lag pad) E := by
  apply Original.from_bytes _ (bound h ok lag pad)
  have upper := h.notify
  refine ⟨h.positive,h.divisible,by omega,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro s t live k valid
  change data a s t (1544+k.val) ≠ invalid at valid
  change data a s t (1544+k.val) < E
  rw [id_eq] at valid ⊢
  exact in_range h.small ok s t live k valid

def reported (a : Arrays) (E : Nat) (d : Fin 2) (r : Fin 8) :=
  rankReduction (Flat.staged (batch a) (raw a)) (E/16) d r 0 +
  rankReduction (Flat.staged (batch a) (raw a)) (E/16) d r 1

theorem output (h : Guards E) (ok : Domain a E) (lag : Fin 3) :
    (∀ d, Q1.Progress.Output.Evening.Fits (app a E lag) d) ↔
      ∀ d r, reported a E d r ≤ 44739242 := by
  have test := Original.output_iff (bound h ok lag (fun _ _ _ _ => 0))
  simp only [Original.reported,restored] at test
  exact test

theorem metadata (a : Arrays) (E : Nat) (lag : Fin 3) (s : Src)
    (c d : Fin 2) (r : Fin 8) :
    Notify.written (batch a) (raw a) E s c d r = (app a E lag).words c d r s :=
  Notify.words (Channel.built (same a) E lag).1 (shape a E lag) s c d r

/-- One point of use for the full input side of a call. This deliberately
does not infer support for a GPU execution from arithmetic conditions. -/
theorem ready (h : Guards E) (ok : Domain a E) (lag : Fin 3) (pad : Padding) :
    let u := supply h ok lag pad
    u.Routed ∧ Fits (Model.layout u) ∧
    (∀ p, InBatch (batch a) p → ∀ k, (batch a).idx p k ≠ invalid →
      ∃ z, Owns (Model.layout u) z ((batch a).idx p k) ∧
        ∀ y, Owns (Model.layout u) y ((batch a).idx p k) → y = z) ∧
    ((∀ d, Q1.Progress.Output.Evening.Fits (app a E lag) d) ↔
      ∀ d r, reported a E d r ≤ 44739242) := by
  have path := route (generated h ok lag pad)
  rw [restored] at path
  exact ⟨path.1,path.2.1,path.2.2,output h ok lag⟩

#assert_proof_axioms Guards.small
#assert_proof_axioms restored
#assert_proof_axioms bound
#assert_proof_axioms shape
#assert_proof_axioms generated
#assert_proof_axioms output
#assert_proof_axioms metadata
#assert_proof_axioms ready
#print axioms restored
#print axioms generated
#print axioms output
#print axioms metadata
#print axioms ready
end Q1.OccurrenceDelivery.LayoutSource.Tensor
