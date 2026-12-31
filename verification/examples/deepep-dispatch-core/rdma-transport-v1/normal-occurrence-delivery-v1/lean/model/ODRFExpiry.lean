import NWPoll

/-! Test each obsolete origin separately in the supplied polling graph.
No read must occur, and there is no time bound shared by the inputs. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (AtRead monotone)
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}

/-- Each earlier source index expires separately after a strict publication.
An index that never denotes a write is harmless by Stream.version.
Zero is included, so initialization must also cease to supply a changed word. -/
def RetireSources (v : Pair.Trace B) (X : Execution Pulse.Node Nat) : Prop :=
  ∀ (c : D) (w : Word) (l : L) (j p : Nat), j < p → Written v (.put c w p) →
    Eventually (fun i => AtRead (v.channel c) i w l →
      X.readsFrom (.get c w i l) ≠ .put c w j)

/-- Finitely many candidate indices precede the publication at p.
The threshold depends on the actual publication and reader. -/
theorem RetireSources.past (h : RetireSources v X) (c : D) (w : Word) (l : L)
    (p : Nat) (wr : Written v (.put c w p)) :
    Eventually (fun i => AtRead (v.channel c) i w l →
      ∀ j, X.readsFrom (.get c w i l) = .put c w j → p ≤ j) := by
  obtain ⟨n,tail⟩ := Eventually.fin
    (fun (j : Fin p) i => AtRead (v.channel c) i w l →
      X.readsFrom (.get c w i l) ≠ .put c w j.val)
    (fun j => h c w l j.val p j.isLt wr)
  exact ⟨n,fun i ge read j rf =>
    Nat.le_of_not_gt (fun lt => tail i ge ⟨j,lt⟩ read rf)⟩

theorem RetireSources.visible (h : RetireSources v X) (s : Stream v X) (c : D) :
    (v.channel c).Visible := by
  intro w l stable
  obtain ⟨a,fixed⟩ := stable
  obtain ⟨p,_,wr,atA⟩ := atState v c w a
  obtain ⟨n,tail⟩ := h.past c w l p wr
  refine ⟨max n a,?_⟩
  intro i ge ask
  obtain ⟨j,born,rf,_⟩ := s.version (c := c) ask
  have le := tail i (Nat.le_trans (Nat.le_max_left _ _) ge) ask j rf
  have last : w.value ((v.channel c).cut p) = w.value ((v.channel c).cut i) :=
    atA.trans (fixed a i (Nat.le_refl _) (Nat.le_trans (Nat.le_max_right _ _) ge))
  apply Nat.le_antisymm (Q1.Progress.Evening.Interval.upper _ _ _ _)
  exact Nat.le_trans (Nat.le_of_eq last.symm)
    (Nat.le_trans (monotone (v.channel c) w le) (Nat.le_of_eq born.value))

#assert_proof_axioms RetireSources
#assert_proof_axioms RetireSources.past
#assert_proof_axioms RetireSources.visible
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
