import RankPlace

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl

-- The first 32 bits of X in the marker experiment. Only rank 0 and
-- rank 8 supply inputs. The encoded epoch is local to one marked run.
def tag (epoch src : Fin 2) (t : Fin 128) : Nat :=
  0x3f000000 + (epoch.val+1)*4096 + (8*src.val+1)*128 + t.val

theorem tag_bits (e s : Fin 2) (t : Fin 128) :
    tag e s t = (0x3f000000 ||| ((e.val+1) <<< 12) ||| ((8*s.val+1) <<< 7) ||| t.val) := by
  have lo : t.val < 2^7 := t.isLt
  have mid : (8*s.val+1) <<< 7 + t.val < 2^12 := by
    rw [Nat.shiftLeft_eq]; omega
  have hi : (e.val+1) <<< 12 + ((8*s.val+1) <<< 7 + t.val) < 2^24 := by
    simp only [Nat.shiftLeft_eq]; omega
  rw [Nat.or_assoc,Nat.or_assoc,← Nat.shiftLeft_add_eq_or_of_lt lo,
      ← Nat.shiftLeft_add_eq_or_of_lt mid,
      show 0x3f000000 = 2^24 * 63 by decide,← Nat.two_pow_add_eq_or_of_lt hi]
  simp only [tag,Nat.shiftLeft_eq]
  omega

theorem tag_bounds (e s : Fin 2) (t : Fin 128) :
    0 < tag e s t ∧ tag e s t < 2^32 := by unfold tag; omega

theorem tag_injective {e f s d : Fin 2} {t u : Fin 128}
    (same : tag e s t = tag f d u) : e = f ∧ s = d ∧ t = u := by
  unfold tag at same
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

-- Within a fixed epoch, destination and channel, each source's admitted
-- FIFO contains distinct original tokens. Avoid assuming injectivity across
-- destinations, since a token can legitimately multicast to both.
def Admissions (token : Fin 2 → Nat → Fin 128) (count : Fin 2 → Nat) : Prop :=
  ∀ s, (List.ofFn fun q : Fin (count s) => token s q.val).Nodup

instance (token : Fin 2 → Nat → Fin 128) (count : Fin 2 → Nat) :
    Decidable (Admissions token count) := by unfold Admissions; infer_instance

def mark (e : Fin 2) (token : Fin 2 → Nat → Fin 128) (job : Fin 2 × Nat) :=
  tag e job.1 (token job.1 job.2)

variable {token : Fin 2 → Nat → Fin 128} {count : Fin 2 → Nat} {e f s : Fin 2}
  {i j q : Nat}

theorem Admissions.injective (a : Admissions token count)
    (hq : q < count s) (hi : i < count s) (eq : token s q = token s i) : q = i := by
  have qIn : q < (List.ofFn fun k : Fin (count s) => token s k.val).length := by simpa
  have iIn : i < (List.ofFn fun k : Fin (count s) => token s k.val).length := by simpa
  exact ((a s).getElem_inj (hi:=qIn) (hj:=iIn)).mp (by simpa)

theorem mark_injective (a : Admissions token count) {x y : Fin 2 × Nat}
    (hx : x.2 < count x.1) (hy : y.2 < count y.1)
    (same : mark e token x = mark f token y) : e = f ∧ x = y := by
  rcases x with ⟨x,q⟩
  rcases y with ⟨y,i⟩
  obtain ⟨epoch,src,tok⟩ := tag_injective same
  change x = y at src
  subst y
  exact ⟨epoch,congrArg (Prod.mk x) (a.injective hx hy tok)⟩

theorem nvl_identity (a : Admissions token count) {jobs : List (Fin 2 × Nat)}
    (unique : jobs.Nodup) (hi : i < jobs.length) (hj : j < jobs.length)
    (bound : ∀ x ∈ jobs, x.2 < count x.1)
    (same : mark e token jobs[i] = mark f token jobs[j]) : e = f ∧ i = j := by
  obtain ⟨epoch,job⟩ := mark_injective a (bound _ (List.getElem_mem hi))
    (bound _ (List.getElem_mem hj)) same
  exact ⟨epoch,(unique.getElem_inj).mp job⟩

-- These comparisons concern whole marked words, within one stream. They
-- cannot distinguish another launch with identical input IDs, a torn
-- access that happens to reconstruct the expected word, or stale bytes
-- outside the tagged word.
theorem nvl_previous (a : Admissions token count) {jobs : List (Fin 2 × Nat)}
    (unique : jobs.Nodup) (hj : j < jobs.length)
    (bound : ∀ x ∈ jobs, x.2 < count x.1) (wrap : 4 ≤ j) :
    mark e token jobs[j-4] ≠ mark e token jobs[j] := by
  intro same
  have eq := (nvl_identity a unique (by omega) hj bound same).2
  omega

theorem rdma_previous (a : Admissions token count)
    (hq : q < count s) (wrap : 4 ≤ q) :
    mark e token (s,q-4) ≠ mark e token (s,q) := by
  intro same
  have eq := (mark_injective a (x:=(s,q-4)) (y:=(s,q))
    (by change q-4 < count s; omega) hq same).2
  have : q-4 = q := congrArg Prod.snd eq
  omega

theorem reject_epoch (different : e ≠ f) (other : Fin 2 → Nat → Fin 128)
    (x y : Fin 2 × Nat) : mark e token x ≠ mark f other y :=
  fun same => different (tag_injective same).1

theorem reject_zero (e : Fin 2) (token : Fin 2 → Nat → Fin 128) (x : Fin 2 × Nat) :
    mark e token x ≠ 0 := Nat.ne_of_gt (tag_bounds _ _ _).1

#assert_proof_axioms tag_bits
#assert_proof_axioms tag_bounds
#assert_proof_axioms tag_injective
#assert_proof_axioms Admissions.injective
#assert_proof_axioms mark_injective
#assert_proof_axioms nvl_identity
#assert_proof_axioms nvl_previous
#assert_proof_axioms rdma_previous
#assert_proof_axioms reject_epoch
#assert_proof_axioms reject_zero

namespace TagExample

def tickets (_ : Fin 2) (q : Nat) := Fin.ofNat 128 (3*q+7)
def n (_ : Fin 2) := 5
def stream : List (Fin 2 × Nat) := [(0,0),(1,0),(0,2),(1,3),(0,4)]
def metadata (job : Fin 2 × Nat) : Fin 2 × Nat := (job.1,255)

theorem detect :
    metadata stream[0] = metadata stream[4] ∧ mark 0 tickets stream[0] ≠ mark 0 tickets stream[4] ∧
    mark 0 tickets stream[4] ≠ mark 1 tickets stream[4] := by
  have distinct : Admissions tickets n := by decide +kernel
  have bound : ∀ x ∈ stream, x.2 < n x.1 := by decide +kernel
  exact ⟨rfl,nvl_previous distinct (jobs:=stream) (j:=4) (by decide +kernel)
    (by decide) bound (by decide), reject_epoch (by decide) _ _ _⟩

theorem duplicate :
    let all := fun (_ : Fin 2) (_ : Nat) => (7 : Fin 128)
    ¬ Admissions all n ∧ mark 0 all stream[0] = mark 0 all stream[4] := by decide +kernel

#assert_proof_axioms detect
#assert_proof_axioms duplicate
end TagExample
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
