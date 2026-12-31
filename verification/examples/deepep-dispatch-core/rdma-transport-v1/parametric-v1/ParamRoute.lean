import CommVerify.ProofAudit
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal


abbrev D := Fin 2
abbrev Lane := Fin 32

-- A single receiver, source peer and channel. targets s is the stable
-- filter of source s, before the two streams interleave in the NVL FIFO.
structure Route where
  n : Nat
  targets : D → List Nat
  base : D → Nat
  src : Nat → D

def count (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => count f s i + if f i = s then 1 else 0

theorem mono (f : Nat → Nat) (s : Nat) {i j : Nat} (h : i ≤ j) :
    count f s i ≤ count f s j := by
  induction j with
  | zero => have : i = 0 := by omega
            rw [this];exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq];exact Nat.le_refl _
    have := ih (by omega)
    rw [count]
    omega

theorem locate (f : Nat → Nat) (s n k : Nat) (h : k < count f s n) :
    ∃ i < n, f i = s ∧ count f s i = k := by
  induction n with
  | zero => simp [count] at h
  | succ n ih =>
    by_cases e : k < count f s n
    · obtain ⟨i,lt,a,b⟩ := ih e
      exact ⟨i,by omega,a,b⟩
    rw [count] at h
    split at h
    · exact ⟨n,by omega,by assumption,by omega⟩
    · omega

namespace Route
variable (r : Route)
abbrev T := Fin r.n
def domain (i : Nat) := (r.src i).val
def ordinal (j : r.T) := count r.domain (r.domain j) j
def token (j : r.T) := ((r.targets (r.src j))[r.ordinal j]?).getD 0
def row (j : r.T) := r.base (r.src j) + r.ordinal j

structure Valid : Prop where
  enough : ∀ s : D, count r.domain s r.n = (r.targets s).length
  order : ∀ s, (r.targets s).Pairwise (· < ·)
  separate : r.base 0 + (r.targets 0).length ≤ r.base 1

theorem total (n : Nat) : count r.domain 0 n + count r.domain 1 n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lo : r.domain n < 2 := (r.src n).isLt
    simp only [count]
    split <;> split <;> omega

namespace Valid
variable {r} (v : r.Valid)
include v

theorem size : (r.targets 0).length + (r.targets 1).length = r.n := by
  rw [← v.enough,← v.enough]
  exact r.total _

omit v in
theorem later (j : r.T) {m : Nat} (h : j.val < m) :
    r.ordinal j < count r.domain (r.domain j) m := by
  have a := mono r.domain (r.domain j) (i:=j.val+1) h
  simp only [count,↓reduceIte] at a
  unfold ordinal
  omega

theorem bound (j : r.T) : r.ordinal j < (r.targets (r.src j)).length := by
  rw [← v.enough];exact later j j.isLt

theorem atToken (j : r.T) : (r.targets (r.src j))[r.ordinal j]? = some (r.token j) := by
  simp [token,List.getElem?_eq_getElem (v.bound j)]

theorem ordered (i j : r.T) (same : r.src i = r.src j) (lt : i.val < j.val) :
    r.ordinal i < r.ordinal j ∧ r.token i < r.token j := by
  have less := later i lt
  have eq : r.domain i = r.domain j := congrArg Fin.val same
  rw [eq] at less
  have b := v.bound i
  have a := v.atToken i
  rw [same] at a b
  have s := List.pairwise_iff_getElem.mp (v.order (r.src j)) _ _ b (v.bound j) less
  rw [List.getElem?_eq_getElem b] at a
  have c := v.atToken j
  rw [List.getElem?_eq_getElem (v.bound j)] at c
  rw [Option.some.inj a,Option.some.inj c] at s
  exact ⟨less,s⟩

theorem unique (i j : r.T) (same : r.src i = r.src j) :
    r.token i = r.token j ∨ r.ordinal i = r.ordinal j → i = j := by
  intro h
  rcases Nat.lt_trichotomy i.val j.val with l|e|g
  · have := v.ordered i j same l;omega
  · exact Fin.ext e
  · have := v.ordered j i same.symm g;omega

theorem disjoint (i j : r.T) (same : r.row i = r.row j) : i=j := by
  have a := v.bound i
  have b := v.bound j
  have order := v.separate
  unfold row at same
  by_cases eq : r.src i = r.src j
  · rw [eq] at same
    exact v.unique i j eq (.inr (by omega))
  have casesD : ∀ s : D, s=0 ∨ s=1 := by decide
  rcases casesD (r.src i) with u|u <;> rcases casesD (r.src j) with w|w <;>
    rw [u,w] at same eq <;> rw [u] at a <;> rw [w] at b <;> first | exact False.elim (eq rfl) | omega

theorem complete (s : D) (a : Nat) :
    a ∈ r.targets s ↔ ∃ j : r.T, r.src j = s ∧ r.token j = a := by
  constructor
  · intro ha
    obtain ⟨q,hq,eq⟩ := List.getElem_of_mem ha
    have lt := hq
    rw [← v.enough] at lt
    obtain ⟨i,hi,src,atQ⟩ := locate r.domain s r.n q lt
    let j : r.T := ⟨i,hi⟩
    have same : r.src j = s := Fin.ext src
    have e : r.ordinal j = q := by unfold ordinal;rw [show r.domain j = s.val from src];exact atQ
    have t := v.atToken j
    rw [same,e,List.getElem?_eq_getElem hq,eq] at t
    exact ⟨j,same,(Option.some.inj t).symm⟩
  · rintro ⟨j,rfl,rfl⟩
    exact List.mem_of_getElem? (v.atToken j)

end Valid

-- Input filtering can include arbitrary holes and empty streams.
def filter (m : Nat) (keep : Nat → Bool) := (List.range m).filter keep

theorem filterOrder (m : Nat) (keep : Nat → Bool) : (filter m keep).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem selected {s : D} {m : Nat} {keep : Nat → Bool} (h : r.targets s = filter m keep)
    (v : r.Valid) (a : Nat) :
    (∃ j : r.T, r.src j = s ∧ r.token j = a) ↔ a < m ∧ keep a = true := by
  rw [← v.complete,h]
  simp [filter]

#assert_proof_axioms selected
#assert_proof_axioms Valid.disjoint
#assert_proof_axioms Valid.unique
end Route
end CommVerify.DeepEP.Normal
