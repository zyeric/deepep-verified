import EightControl
import CommVerify.EventGraph

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.Prehead
open CommVerify.EventGraph

-- None selects a true flag, some k selects the active head, even when
-- the writer has retired in the meantime.
abbrev Operand := Option Nat
abbrev Scan := Peer → Operand

def floorOf (count : Nat) (vs : List Operand) : Nat :=
  vs.foldr (fun v acc => min (v.getD count) acc) count

theorem lower {count : Nat} {vs : List Operand} {v : Operand} (mem : v ∈ vs) :
    floorOf count vs ≤ v.getD count := by
  induction vs with
  | nil => contradiction
  | cons x xs ih =>
    change min (x.getD count) (floorOf count xs) ≤ _
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih rest)

variable {E A : Type} {m : Group} {xs : List Entry}
  {p : Program E A Nat} {e : Execution E Nat}

def encoded (v : Operand) := v.getD 1

-- One source and channel. Uses include any lane's last inspection.
structure MapToEvents (m : Group) (xs : List Entry) (p : Program E A Nat)
    (e : Execution E Nat) where
  operand : Entry → Scan
  pub : Peer → Operand → E
  load : Entry → Peer → E
  issue : Entry → E
  replace : Nat → E
  uses : Peer → Nat → E → Prop
  read : ∀ x ∈ xs, ∀ r, p.access (load x r) = .read
  value : ∀ x ∈ xs, ∀ r, e.readValue (load x r) = encoded (operand x r)
  -- One writer per cell, no aliasing across epochs or counter wrap.
  unique : ∀ x ∈ xs, ∀ r w, p.access w = .write →
    p.address w = p.address (load x r) → p.writeValue w = encoded (operand x r) →
    0 < encoded (operand x r) → w = pub r (operand x r)
  scanned : ∀ x ∈ xs, ∀ r, p.programOrder (load x r) (issue x)
  -- Separate reverse-credit transport and sender mapping.
  remote : ∀ x ∈ xs, ∀ a (j : Fin (m.rows a).length),
    (m.rows a)[j].head = x.2.1 → x.2.2 < (m.rows a)[j].admit →
    e.cause (issue x) (replace j.val)

variable (d : MapToEvents m xs p e)

def Minimum (count : Nat) (entries : List Entry) (samples : Entry → Scan) :=
  ∀ x ∈ entries, x.2.1 = floorOf count (List.ofFn (samples x)) ∧
    ∃ r, samples x r = some x.2.1

instance (count : Nat) (entries : List Entry) (samples : Entry → Scan) :
    Decidable (Minimum count entries samples) := by unfold Minimum; infer_instance

def Published : Prop := ∀ x ∈ xs, ∀ r,
  p.release (d.pub r (d.operand x r)) ∧ p.acquire (d.load x r) ∧
  p.scopeCompatible (d.pub r (d.operand x r)) (d.load x r)

-- Only correctly participating matching barriers supply the middle edge.
structure Joins : Prop where
  ordered : ∀ x ∈ xs, ∀ r q u, d.uses r q u → q < (d.operand x r).getD m.count →
    ∃ arrive depart, p.programOrder u arrive ∧ (arrive = depart ∨ e.cause arrive depart) ∧
      p.programOrder depart (d.pub r (d.operand x r))

variable (folded : Minimum m.count xs d.operand)
include folded

theorem observed (h : Consistent p e) {x : Entry} (hx : x ∈ xs)
    (r : Peer) {q : Nat} (lt : q < x.2.1) :
    q < (d.operand x r).getD m.count ∧
    e.readsFrom (d.load x r) = d.pub r (d.operand x r) := by
  have covered : q < (d.operand x r).getD m.count := by
    rw [(folded x hx).1] at lt
    exact Nat.lt_of_lt_of_le lt (lower (List.mem_ofFn.mpr ⟨r,rfl⟩))
  have read := d.read x hx r
  refine ⟨covered, d.unique x hx r _ (h.rfIsWrite read) (h.rfSameAddress read)
    ((h.valueAgreement read).symm.trans (d.value x hx r)) ?_⟩
  cases hv : d.operand x r with
  | none => exact Nat.zero_lt_one
  | some k => rw [hv] at covered; exact Nat.lt_of_le_of_lt (Nat.zero_le _) covered

theorem beforeIssue (h : Consistent p e) (localJoin : Joins d) (shared : Published d)
    {x : Entry} (hx : x ∈ xs) {r : Peer} {q : Nat} {u : E}
    (used : d.uses r q u) (lt : q < x.2.1) :
    e.cause u (d.issue x) := by
  obtain ⟨bound, rf⟩ := observed d folded h hx r lt
  obtain ⟨arrive,depart,left,middle,right⟩ := localJoin.ordered x hx r q u used bound
  obtain ⟨rel,acq,scope⟩ := shared x hx r
  have tail := h.handoff (d.read x hx r) rf rel acq scope right (d.scanned x hx r)
  apply h.causeTrans (h.programOrderCausal left)
  rcases middle with rfl | edge
  · exact tail
  · exact h.causeTrans edge tail

-- Do not assume a logical finish timestamp orders the hardware access.
theorem reuse (w : Evidence m xs) (h : Consistent p e)
    (localJoin : Joins d) (shared : Published d)
    (a r : Peer) (q : Fin (m.rows r).length) (j : Fin (m.rows a).length)
    (older : q.val < j.val) (same : q.val % 4 = j.val % 4)
    {u : E} (used : d.uses r q.val u) :
    (m.rows r)[q].finish < (m.rows a)[j].admit ∧ e.cause u (d.replace j.val) ∧
    (p.access u = .read → e.readsFrom u ≠ d.replace j.val) := by
  obtain ⟨⟨room,_⟩,_,_,sample⟩ := (w.aligned a).2 j
  have covered : q.val < (m.rows a)[j].head := by omega
  rcases sample with zero | ⟨x,hx,eq,_,prior⟩
  · omega
  have path := h.causeTrans (beforeIssue d folded h localJoin shared hx used (eq ▸ covered))
    (d.remote x hx a j eq prior)
  exact ⟨w.reuseAll a r q j older same, path, fun read => h.noFutureSource read path⟩

def Ordered := ∀ a r : Peer, ∀ q : Fin (m.rows r).length, ∀ j : Fin (m.rows a).length,
  q.val < j.val → q.val % 4 = j.val % 4 →
  ∀ {u : E}, d.uses r q.val u → e.cause u (d.replace j.val)

omit folded in
theorem bind (w : Evidence m xs) {samples : Entry → Scan}
    (ok : Minimum m.count xs samples) (matchScan : d.operand = samples)
    (h : Consistent p e) (localJoin : Joins d) (shared : Published d)
    (a r : Peer) (q : Fin (m.rows r).length) (j : Fin (m.rows a).length)
    (older : q.val < j.val) (same : q.val % 4 = j.val % 4)
    {u : E} (used : d.uses r q.val u) :
    e.cause u (d.replace j.val) :=
  (reuse d (matchScan.symm ▸ ok) w h localJoin shared a r q j older same used).2.1

#assert_proof_axioms bind
#assert_proof_axioms observed
#assert_proof_axioms beforeIssue
#assert_proof_axioms reuse
end N9.Handoff.Cache.Fixed.Rdma.Eight.Prehead
