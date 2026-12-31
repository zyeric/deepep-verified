import ReturnPath

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin
open CommVerify.EventGraph Prehead

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat}
  {m : Group} {xs : List Entry} {ops : Entry → Prehead.Scan}

-- Only the operand actually used in the minimum needs to carry an edge.
-- The flag and the head for each peer are distinct locations.
structure Shared (p : Program E A Nat) (e : Execution E Nat)
    (f : Forward m p e) (t : Return m xs p e) (ops : Entry → Prehead.Scan) where
  cell : Peer → Bool → A
  load : Entry → Peer → E
  reads : ∀ x ∈ xs, ∀ r, p.access (load x r) = .read ∧
    p.address (load x r) = cell r (ops x r).isSome ∧
    e.readValue (load x r) = encoded (ops x r) ∧ p.acquire (load x r) ∧
    p.programOrder (load x r) (t.issue x.2.1)
  writers : ∀ r kind w, p.access w = .write → p.address w = cell r kind →
    p.writeValue w = 0 ∨ ∃ v, v.isSome = kind ∧ w = f.publication r v ∧
      p.writeValue w = encoded v
  release : ∀ r v, reaches m.count v (traces (f.offers r) 0) → p.release (f.publication r v)
  cta : ∀ x ∈ xs, ∀ r, p.scopeCompatible (f.publication r (ops x r)) (load x r)

def Bounded (xs : List Entry) :=
  ∀ x ∈ xs, 0 < x.2.1 ∧ x.2.1 < 2147483648

def Admitted (m : Group) (xs : List Entry) :=
  ∀ a, ∀ j : Fin (m.rows a).length, let h := (m.rows a)[j].head
    j.val < h + 4 ∧ (h = 0 ∨ ∃ x ∈ xs, h = x.2.1)

def Reached (n : Nat) (xs : List Entry) (ops : Entry → Prehead.Scan) (offers : Peer → Offers) :=
  ∀ x ∈ xs, ∀ r, reaches n (ops x r) (traces (offers r) 0)

instance (n : Nat) (v : Operand) (bs : List (List Bool)) : Decidable (reaches n v bs) := by
  cases v <;> unfold reaches <;> infer_instance

instance (xs : List Entry) : Decidable (Bounded xs) := by unfold Bounded; infer_instance
instance (m : Group) (xs : List Entry) : Decidable (Admitted m xs) := by
  unfold Admitted; infer_instance
instance (n : Nat) (xs : List Entry) (ops : Entry → Prehead.Scan) (offers : Peer → Offers) :
    Decidable (Reached n xs ops offers) := by unfold Reached; infer_instance

variable (f : Forward m p e) (t : Return m xs p e) (s : Shared p e f t ops)

theorem word {v u : Operand} (kind : v.isSome = u.isSome) (value : encoded v = encoded u) :
    v = u := by cases v <;> cases u <;> simp_all [encoded]

def mapping (h : Consistent p e) (small : Bounded xs) : MapToEvents m xs p e where
  operand := ops
  pub := f.publication
  load := s.load
  issue x := t.issue x.2.1
  replace := t.replace
  uses := f.cut
  read x hx r := (s.reads x hx r).1
  value x hx r := (s.reads x hx r).2.2.1
  unique := by
    intro x hx r w wr addr val pos
    rcases s.writers r _ w wr (addr.trans (s.reads x hx r).2.1) with init | ⟨v,k,eq,written⟩
    · omega
    rw [word k (written.symm.trans val)] at eq
    exact eq
  scanned x hx r := (s.reads x hx r).2.2.2.2
  remote x hx a j head _ := (t.link h small x hx a j head).1

def Protected (t : Return m xs p e) (f : Forward m p e) :=
  ∀ a r : Peer, ∀ q : Nat, ∀ j : Fin (m.rows a).length,
    q < j.val → q % 4 = j.val % 4 →
    ∀ u, f.actual r q u → e.cause u (t.replace j.val) ∧ p.access (t.replace j.val) = .write ∧
      (p.access u = .read → e.readsFrom u ≠ t.replace j.val)

include s in
theorem close (h : Consistent p e) (small : Bounded xs) (valid : Reached m.count xs ops f.offers)
    (folded : Minimum m.count xs ops) (ok : Admitted m xs) : Protected t f := by
  let d := mapping f t s h small
  have join : Joins d := f.join d rfl rfl valid
  have pub : Published d := fun x hx r =>
    ⟨s.release r _ (valid x hx r), (s.reads x hx r).2.2.2.1, s.cta x hx r⟩
  intro a r q j older same u actual
  obtain ⟨room,sample⟩ := ok a j
  have covered : q < (m.rows a)[j].head := by omega
  rcases sample with zero | ⟨x,hx,eq⟩
  · omega
  obtain ⟨edge,wr⟩ := t.link h small x hx a j eq
  have path : e.cause u (t.issue x.2.1) := by
    rcases actual with maskRead | payload
    · exact beforeIssue d folded h join pub hx (r := r) (Or.inl maskRead) (eq ▸ covered)
    obtain ⟨hit,done⟩ := f.complete h r q u payload
    exact h.causeTrans done (beforeIssue d folded h join pub hx (r := r)
      (Or.inr ⟨hit,rfl⟩) (eq ▸ covered))
  have total := h.causeTrans path edge
  exact ⟨total,wr,fun read => h.noFutureSource read total⟩

-- The older control histories provide the admission lemma without any
-- new ordering axiom on finish timestamps.
theorem fromHistory (w : Evidence m xs) : Admitted m xs := by
  intro a j
  obtain ⟨⟨room,_⟩,_,_,sample⟩ := (w.aligned a).2 j
  refine ⟨room,?_⟩
  rcases sample with zero | ⟨x,hx,eq,_⟩
  · exact .inl zero
  · exact .inr ⟨x,hx,eq⟩

#assert_proof_axioms mapping
#assert_proof_axioms close
#assert_proof_axioms fromHistory
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin
