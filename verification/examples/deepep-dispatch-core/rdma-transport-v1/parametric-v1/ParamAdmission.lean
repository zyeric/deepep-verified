import ParamSites
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal
open CommVerify.EventGraph

namespace Q
variable {q : Q}

-- observed stores zero for an unobserved (no-hit) head, else head+1.
structure Credit where
  chunk : Nat
  cache : List Nat
  observed : List Nat

def prev (xs : List Nat) (i : Nat) := if i=0 then 0 else xs[i-1]?.getD 0
def beginAt (q : Q) (k : q.Scan) := prev q.tails k.val
def Credit.used (c : Credit) (i : Nat) := c.cache[i]?.getD 0
def Credit.permit (c : Credit) (q : Q) (k : q.Scan) :=
  let a := q.beginAt k
  let b := q.top k
  let old := prev c.cache k.val
  let g := c.used k.val
  old ≤ g ∧ g ≤ a ∧ a ≤ b ∧ b ≤ a+c.chunk ∧ a+c.chunk ≤ g+q.capacity ∧
  (a+c.chunk ≤ old+q.capacity → g = old) ∧
  (g = 0 ∨ q.paid g) ∧ c.observed[k.val]? = some (if a=b then 0 else g+1)

instance (c : Credit) (q : Q) (k : q.Scan) : Decidable (c.permit q k) := by
  unfold Credit.permit;dsimp only;infer_instance

def Credit.fits (c : Credit) (q : Q) :=
  0 < c.chunk ∧ c.cache.length = q.tails.length ∧ c.observed.length = q.tails.length ∧
  ∀ k, c.permit q k

instance (c : Credit) (q : Q) : Decidable (c.fits q) := by unfold Credit.fits;infer_instance

def contains (q : Q) (k : q.Scan) (j : q.I) := q.beginAt k ≤ j.val ∧ j.val < q.top k

namespace Valid
variable (h : q.Valid)
include h

theorem fromScan (j : q.I) : ∃ k, q.contains k j := by
  suffices aux : ∀ k : q.Scan, j.val < q.top k → ∃ i, q.contains i j by
    apply aux (h.select (h.endpoint j))
    rw [h.chosen];exact (h.partition j).1
  intro ⟨k,b⟩ lt
  induction k with
  | zero => exact ⟨_,Nat.zero_le _,lt⟩
  | succ k ih =>
    let i : q.Scan := ⟨k,by omega⟩
    by_cases early : j.val < q.top i
    · exact ih i.isLt early
    have eq : q.beginAt ⟨k+1,b⟩ = q.top i := by
      simp [beginAt,prev,top,i,List.getElem?_eq_getElem (show k < q.tails.length by omega)]
    exact ⟨_,eq.symm ▸ Nat.le_of_not_gt early,lt⟩

theorem preceding (i k : q.Scan) (lt : i.val < k.val) : q.top i ≤ q.beginAt k := by
  let a : q.Scan := ⟨k.val-1,by omega⟩
  have eq : q.beginAt k = q.top a := by
    simp [beginAt,prev,show k.val ≠ 0 by omega,a,top,
          List.getElem?_eq_getElem (show k.val-1 < q.tails.length by omega)]
  rw [eq]
  have le : i.val ≤ a.val := by unfold a;simp;omega
  rcases Nat.lt_or_eq_of_le le with u|u
  · exact List.pairwise_iff_getElem.mp h.ordered _ _ i.isLt a.isLt u
  · rw [Fin.ext u];exact Nat.le_refl _

theorem oneScan {j : q.I} {i k : q.Scan} (a : q.contains i j) (b : q.contains k j) : i=k := by
  rcases Nat.lt_trichotomy i.val k.val with l|e|g
  · exact False.elim (Nat.not_le_of_gt a.2 (Nat.le_trans (h.preceding i k l) b.1))
  · exact Fin.ext e
  · exact False.elim (Nat.not_le_of_gt b.2 (Nat.le_trans (h.preceding k i g) a.1))

end Valid
namespace Credit
variable {h : q.Valid} {c : Credit}

theorem funded (ok : c.fits q) (k : q.Scan) (j : q.Wrap) (inRange : q.contains k j.val) :
    q.paid (c.used k.val) ∧ c.used k.val ≤ j.val.val ∧ j.val.val < c.used k.val+q.capacity := by
  have ⟨_,l,_,m,n,_,pd,_⟩ := ok.2.2.2 k
  have ⟨a,b⟩ := inRange
  have w := j.property
  exact ⟨pd.resolve_left (by omega),by omega,by omega⟩

noncomputable def plan (h : q.Valid) (ok : c.fits q) : Plan h where
  grant j := ⟨_,(funded ok _ j (Classical.choose_spec (h.fromScan j.val))).1⟩
  room j := (funded ok _ j (Classical.choose_spec (h.fromScan j.val))).2

def Matches (c : Credit) (e : q.Ex) := ∀ (k : q.Scan) (j : q.Wrap),
    q.contains k j.val → e.readValue (.poll j) = c.used k.val

theorem witness (h : q.Valid) (ok : c.fits q) (d : Input) (hd : legal d q) (init : Cell → Nat) :
    ∃ v : Values q, v.initial = init ∧ ∃ e, Run d h v e ∧ c.Matches e := by
  obtain ⟨v,hv,e,r,rf⟩ := (plan h ok).witness d hd init
  refine ⟨v,hv,e,r,?_⟩
  intro k j mem
  rw [r.ok.valueAgreement (r:=.poll j) rfl,rf,h.oneScan mem (Classical.choose_spec (h.fromScan j.val))]
  rfl

theorem actual {d : Input} {v : Values q} {e : q.Ex} (r : Run d h v e)
    (same : c.Matches e) (k : q.Scan) (j : q.Wrap) (hit : q.contains k j.val) :
    ∃ a : q.End, e.readsFrom (.poll j) = .pay a ∧ a.val=c.used k.val ∧ a.val<q.n := by
  obtain ⟨a,src,le,_⟩ := r.granted j
  have eq := same k j hit
  rw [r.ok.valueAgreement (r:=.poll j) rfl,src] at eq
  exact ⟨a,src,eq,Nat.lt_of_le_of_lt le j.val.isLt⟩
end Credit

structure Sample where
  record : Record
  credit : Credit

def Sample.check (a : Sample) :=
  a.record.check ∧ small a.record.p a.record.q ∧ a.credit.fits a.record.q

instance (a : Sample) : Decidable a.check := by unfold Sample.check;infer_instance

theorem checkedCons (a : Sample) (xs : List Sample) (ha : a.check)
    (hx : ∀ b ∈ xs, b.check) : ∀ b ∈ a::xs, b.check := by
  intro b mem
  rcases List.mem_cons.mp mem with e|e
  · exact e.symm ▸ ha
  · exact hx b e

#assert_proof_axioms Credit.witness
#assert_proof_axioms Credit.actual
end Q
end CommVerify.DeepEP.Normal
