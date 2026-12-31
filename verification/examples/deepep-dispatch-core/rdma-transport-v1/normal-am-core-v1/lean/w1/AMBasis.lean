import AMOrder

/-! Transitive reduction inside the local conflicts. A read dominates
the edge from its source to the following write if it lies between
them. An open writer need not have any reader, so adjacent writes with
no intervening access must still be ordered. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {E A V : Type} {P : Program E A V} {X : Execution E V}
  {R T : E → E → Prop} {i j : E}

def basis (P : Program E A V) (i j : E) :=
  localOrder P i j ∧ ¬ ∃ k, localOrder P i k ∧ localOrder P k j

inductive Chain (R : E → E → Prop) : E → E → Prop
  | edge {x y} : R x y → Chain R x y
  | join {x y z} : Chain R x y → Chain R y z → Chain R x z

theorem Chain.head (p : Chain R i j) : R i j ∨ ∃ k, R i k ∧ Chain R k j := by
  induction p with
  | edge e => exact .inl e
  | join _ b ha _ =>
    rcases ha with e | ⟨_,x,y⟩
    · exact .inr ⟨_,e,b⟩
    exact .inr ⟨_,x,.join y b⟩

theorem Chain.last (p : Chain R i j) : R i j ∨ ∃ k, Chain R i k ∧ R k j := by
  induction p with
  | edge e => exact .inl e
  | join a _ _ hb =>
    rcases hb with e | ⟨_,x,y⟩
    · exact .inr ⟨_,a,e⟩
    exact .inr ⟨_,.join a x,y⟩

theorem Chain.enlarge (p : Chain R i j) (sub : ∀ x y, R x y → T x y) :
    Chain T i j := by
  induction p with
  | edge e => exact .edge (sub _ _ e)
  | join _ _ a b => exact .join a b

theorem Chain.bounds (p : Chain R i j) (clk : Clocked P)
    (sub : ∀ x y, R x y → localOrder P x y) :
    P.programOrder i j ∧ P.address i = P.address j := by
  induction p with
  | edge e => exact ⟨(sub _ _ e).1,(sub _ _ e).2.1⟩
  | join _ _ a b => exact ⟨clk.trans a.1 b.1,a.2.trans b.2⟩

theorem Chain.causal (p : Chain R i j) (ok : Consistent (ordered P R) X) :
    X.cause i j := by
  induction p with
  | edge e => exact ok.programOrderCausal e
  | join _ _ a b => exact ok.causeTrans a b

/-- Minimality here is for generating all local conflicts by nonempty
paths of local conflicts. Allowing cross-cell edges would change this
question, as would asking only about a chosen returned value. -/
theorem indispensable (clk : Clocked P) (sub : ∀ x y, R x y → localOrder P x y)
    (key : basis P i j) (path : Chain R i j) : R i j := by
  rcases key.1.2.2 with ⟨wi,_⟩ | ⟨_,wj⟩
  · rcases path.last with direct | ⟨k,front,last⟩
    · exact direct
    have a := front.bounds clk sub
    have b := sub _ _ last
    have access : P.access k = .read ∨ P.access k = .write :=
      b.2.2.elim (fun h => .inr h.1) (fun h => .inl h.1)
    exact (key.2 ⟨k,⟨a.1,a.2,.inl ⟨wi,access⟩⟩,b⟩).elim
  rcases path.head with direct | ⟨k,first,rest⟩
  · exact direct
  have a := sub _ _ first
  have b := rest.bounds clk sub
  have access : P.access k = .read ∨ P.access k = .write :=
    a.2.2.elim (fun h => h.2) (fun h => .inr h.2)
  apply False.elim
  apply key.2
  refine ⟨k,a,b.1,b.2,?_⟩
  rcases access with rd | wr
  · exact .inr ⟨rd,wj⟩
  exact .inl ⟨wr,.inr wj⟩

def Increasing (P : Program E A V) (gen : E → Nat) :=
  ∀ i j, P.access i = .write → P.access j = .write → P.address i = P.address j →
    P.programOrder i j → gen i < gen j

/-- No rank is required for reads or for the union of distinct cells.
The bound on writers before a read will come from its interval. -/
def Ranked (P : Program E A V) :=
  ∃ gen, Increasing P gen ∧ ∀ j, P.access j = .read → ∃ limit : Nat,
    ∀ i, P.access i = .write → P.address i = P.address j →
      P.programOrder i j → gen i < limit

theorem Ranked.mask (h : Ranked P) (live : E → Prop) :
    Ranked (_root_.W2.Mask.program P live) := by
  obtain ⟨gen,inc,cap⟩ := h
  refine ⟨gen,?_,?_⟩
  · intro x y wx wy eq po
    exact inc x y (_root_.W2.Mask.wr.mp wx).2 (_root_.W2.Mask.wr.mp wy).2 eq po.2.2
  intro y rd
  obtain ⟨n,lim⟩ := cap y (_root_.W2.Mask.rd.mp rd).2
  exact ⟨n,fun x wr eq po => lim x (_root_.W2.Mask.wr.mp wr).2 eq po.2.2⟩

def Inside (P : Program E A V) (i j w : E) :=
  P.access w = .write ∧ P.address i = P.address w ∧
    P.programOrder i w ∧ P.programOrder w j

/-- With no intermediate write there is either a basis edge or a
two-edge chain through a read. No ordering of the reads is required. -/
theorem bridge (clk : Clocked P) (pair : localOrder P i j)
    (empty : ¬ ∃ k, Inside P i j k) : Chain (basis P) i j := by
  by_cases has : ∃ k, localOrder P i k ∧ localOrder P k j
  · obtain ⟨k,left,right⟩ := has
    have no : P.access k ≠ .write :=
      fun wr => empty ⟨k,wr,left.2.1,left.1,right.1⟩
    refine .join (.edge ⟨left,?_⟩) (.edge ⟨right,?_⟩)
    · rintro ⟨w,a,b⟩
      have wr : P.access w = .write := b.2.2.elim And.left (fun h => (no h.2).elim)
      exact empty ⟨w,wr,a.2.1,a.1,clk.trans b.1 right.1⟩
    rintro ⟨w,a,b⟩
    have wr : P.access w = .write := a.2.2.elim (fun h => (no h.1).elim) And.right
    exact empty ⟨w,wr,left.2.1.trans a.2.1,clk.trans left.1 a.1,b.1⟩
  exact .edge ⟨pair,has⟩

/-- Split on any intermediate writer. The decreasing measure bounds
only writers on this cell, even when the timestamp type has limit points. -/
theorem bridgeBound (clk : Clocked P) {gen : E → Nat} (inc : Increasing P gen)
    (budget : Nat) :
    ∀ i j : E, ∀ low high : Nat, localOrder P i j → high - low ≤ budget →
      (∀ w, Inside P i j w → low ≤ gen w ∧ gen w < high) → Chain (basis P) i j := by
  induction budget using Nat.strongRecOn with
  | ind n ih =>
    intro i j low high pair width bound
    by_cases someMid : ∃ k, Inside P i j k
    · obtain ⟨k,mid⟩ := someMid
      obtain ⟨lo,hi⟩ := bound k mid
      have left : localOrder P i k := by
        refine ⟨mid.2.2.1,mid.2.1,?_⟩
        rcases pair.2.2 with ⟨wi,_⟩ | ⟨ri,_⟩
        · exact .inl ⟨wi,.inr mid.1⟩
        exact .inr ⟨ri,mid.1⟩
      have right : localOrder P k j := by
        refine ⟨mid.2.2.2,mid.2.1.symm.trans pair.2.1,.inl ⟨mid.1,?_⟩⟩
        exact pair.2.2.elim And.right (fun h => .inr h.2)
      refine .join (ih (gen k - low) (by omega) i k low (gen k) left (Nat.le_refl _) ?_)
        (ih (high - (gen k+1)) (by omega) k j (gen k+1) high right (Nat.le_refl _) ?_)
      · intro w z
        exact ⟨(bound w ⟨z.1,z.2.1,z.2.2.1,clk.trans z.2.2.2 right.1⟩).1,
          inc w k z.1 mid.1 (z.2.1.symm.trans mid.2.1) z.2.2.2⟩
      intro w z
      exact ⟨inc k w mid.1 z.1 z.2.1 z.2.2.1,
        (bound w ⟨z.1,mid.2.1.trans z.2.1,clk.trans left.1 z.2.2.1,z.2.2.2⟩).2⟩
    exact bridge clk pair someMid

theorem basis_closes (clk : Clocked P) (rank : Ranked P) :
    Covers P (Chain (basis P)) := by
  obtain ⟨gen,inc,cap⟩ := rank
  intro i j pair
  have top : P.access j = .read ∨ P.access j = .write :=
    pair.2.2.elim And.right (fun h => .inr h.2)
  have upper : ∃ n : Nat, ∀ w, Inside P i j w → gen w < n := by
    rcases top with rd | wr
    · obtain ⟨lim,below⟩ := cap j rd
      exact ⟨lim,fun w h => below w h.1 (h.2.1.symm.trans pair.2.1) h.2.2.2⟩
    exact ⟨gen j,fun w h => inc w j h.1 wr (h.2.1.symm.trans pair.2.1) h.2.2.2⟩
  obtain ⟨n,less⟩ := upper
  exact bridgeBound clk inc n i j 0 n pair (by omega) (fun w h => ⟨Nat.zero_le _,less w h⟩)

theorem basis_generates (clk : Clocked P) (rank : Ranked P)
    (keep : ∀ x y, basis P x y → R x y) : Covers P (Chain R) :=
  fun i j h => (basis_closes clk rank i j h).enlarge keep

theorem basis_iff (clk : Clocked P) (rank : Ranked P)
    (sub : ∀ x y, R x y → localOrder P x y) :
    Covers P (Chain R) ↔ ∀ x y, basis P x y → R x y :=
  ⟨fun cov x y key => indispensable clk sub key (cov x y key.1),basis_generates clk rank⟩

theorem basis_cause (clk : Clocked P) (rank : Ranked P)
    (keep : ∀ x y, basis P x y → R x y) (ok : Consistent (ordered P R) X) :
    Covers P X.cause :=
  fun i j h => (basis_generates clk rank keep i j h).causal ok

theorem basis_restore (clk : Clocked P) (rank : Ranked P)
    (keep : ∀ x y, basis P x y → R x y) (ok : Consistent (ordered P R) X) :
    Consistent P (liftSerial P X) :=
  restore_cause clk (basis_cause clk rank keep ok) ok

/-- The same execution validates the full local-conflict program,
even if the actual PO includes additional nonlocal dependencies. -/
theorem basis_local (clk : Clocked P) (rank : Ranked P)
    (keep : ∀ x y, basis P x y → R x y) (ok : Consistent (ordered P R) X) :
    Consistent (ordered P (localOrder P)) X :=
  revise (P := P) (R := R) (S := localOrder P) (T := X.cause) ok
    (basis_cause clk rank keep ok) (fun r => ok.directSyncCausal (r := r))
    ok.causeTrans ok.causeIrrefl (fun _ _ h _ => h)

theorem basis_same (clk : Clocked P) (rank : Ranked P) (X : Execution E V) :
    Consistent (ordered P (basis P)) X ↔ Consistent (ordered P (localOrder P)) X :=
  ⟨basis_local clk rank (fun _ _ h => h),
    weaken (P := ordered P (localOrder P)) (R := basis P) (fun _ _ h => h.1)⟩

/-- Retaining the interior of each local two-edge path suffices for
exact commutation with restriction. -/
theorem basis_mask (P : Program E A V) (live : E → Prop)
    (closed : ∀ i k j, live i → live j → localOrder P i k → localOrder P k j → live k) :
    restricted (basis P) live = basis (_root_.W2.Mask.program P live) := by
  funext i j
  apply propext
  simp only [basis,← local_mask P live,restricted]
  constructor
  · rintro ⟨a,b,e,no⟩
    refine ⟨⟨a,b,e⟩,?_⟩
    rintro ⟨k,⟨_,_,ik⟩,_,_,kj⟩
    exact no ⟨k,ik,kj⟩
  rintro ⟨⟨a,b,e⟩,no⟩
  refine ⟨a,b,e,?_⟩
  rintro ⟨k,ik,kj⟩
  have inside := closed i k j a b ik kj
  exact no ⟨k,⟨a,inside,ik⟩,inside,b,kj⟩

#assert_proof_axioms Chain.head
#assert_proof_axioms Chain.last
#assert_proof_axioms Chain.enlarge
#assert_proof_axioms Chain.bounds
#assert_proof_axioms Chain.causal
#assert_proof_axioms indispensable
#assert_proof_axioms Ranked.mask
#assert_proof_axioms bridge
#assert_proof_axioms bridgeBound
#assert_proof_axioms basis_closes
#assert_proof_axioms basis_generates
#assert_proof_axioms basis_iff
#assert_proof_axioms basis_cause
#assert_proof_axioms basis_restore
#assert_proof_axioms basis_local
#assert_proof_axioms basis_same
#assert_proof_axioms basis_mask
#print axioms basis_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM
