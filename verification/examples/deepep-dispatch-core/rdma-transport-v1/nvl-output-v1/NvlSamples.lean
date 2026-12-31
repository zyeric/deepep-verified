import TicketId

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

open Device
namespace Check
abbrev Tokens := List (Fin 128)
def tok (a b : Tokens) (s : Fin 2) (q : Nat) :=
  ((if s = 0 then a else b)[q]?).getD 0
def size (a b : Tokens) (s : Fin 2) := (if s = 0 then a else b).length

-- One row links an actual hit to the two shared readbacks, the
-- receiver cursor, and all four final X entries in the marked runs.
structure Record where
  source : Nat
  row : Nat
  head : Nat
  tail : Nat
  pre : Nat
  post : Nat
  first : Nat
  second : Nat
  results : List Nat

abbrev Jobs := List (Fin 2 × Nat)

def agrees (ep : Fin 2) (a b : Tokens) (base : Fin 2 → Nat) (js : Jobs)
    (i : Nat) (job : Fin 2 × Nat) (u : Record) :=
  let want := mark ep (tok a b) job
  job.2 < size a b job.1 ∧ u.source = job.1.val ∧ u.row = place base js i ∧
  u.head ≤ i ∧ i < u.head + 4 ∧ i < u.tail ∧ u.tail ≤ js.length ∧
  u.pre = i%2 ∧ u.post = (i+1)%2 ∧ u.first = want ∧ u.second = want ∧
  u.results = [want,want,want,want]

instance (ep : Fin 2) (a b : Tokens) (base : Fin 2 → Nat) (js : Jobs)
    (i : Nat) (job : Fin 2 × Nat) (u : Record) : Decidable (agrees ep a b base js i job u) := by
  unfold agrees; infer_instance

def valid (ep : Fin 2) (a b : Tokens) (base : Fin 2 → Nat) (js : Jobs) (us : List Record) :=
  Split base js ∧ js.length = us.length ∧
    ∀ z ∈ (js.zip us).zipIdx, agrees ep a b base js z.2 z.1.1 z.1.2

instance (ep : Fin 2) (a b : Tokens) (base : Fin 2 → Nat) (js : Jobs) (us : List Record) :
    Decidable (valid ep a b base js us) := by unfold valid; infer_instance

variable {ep : Fin 2} {a b : Tokens} {base : Fin 2 → Nat} {js : Jobs} {us : List Record}

theorem each (h : valid ep a b base js us) (i : Nat) (hi : i < js.length) :
    agrees ep a b base js i (js[i]) (us[i]'(h.2.1 ▸ hi)) := by
  have hu : i < us.length := h.2.1 ▸ hi
  apply h.2.2 ((js[i],us[i]),i)
  exact List.mem_iff_getElem?.mpr ⟨i,by
    rw [List.getElem?_eq_getElem (by simp; omega),List.getElem_zipIdx,List.getElem_zip,Nat.zero_add]⟩

-- This negative control is per observed job, including those with
-- identical SourceMeta and the same phase as a prior ticket.
theorem rejects (input : Admissions (tok a b) (size a b))
    (h : valid ep a b base js us) (unique : js.Nodup) (i : Nat) (hi : i < js.length)
    (wrap : 4 ≤ i) :
    (us[i]'(h.2.1 ▸ hi)).second ≠ mark ep (tok a b) js[i-4] := by
  have bound : ∀ z ∈ js, z.2 < size a b z.1 := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
    exact (each h j hj).1
  have row := each h i hi
  unfold agrees at row
  have eq := row.2.2.2.2.2.2.2.2.2.2.1
  rw [eq]
  exact Ne.symm (nvl_previous input unique hi bound wrap)

#assert_proof_axioms each
#assert_proof_axioms rejects
end Check
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
