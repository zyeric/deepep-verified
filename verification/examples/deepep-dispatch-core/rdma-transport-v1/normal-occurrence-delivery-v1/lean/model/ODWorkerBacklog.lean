import ODWorkerLoop

/-! Demand is determined by a finite poll at the current state. A grant
can rotate past an inactive cell, and need not touch any waiting site.
Bounds below count this actor's own grants, including empty polls. -/
namespace Q1.OccurrenceDelivery.SourceCall.Retry.Crew.Demand
open Q1.Progress
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def Ready (B : Launch) (x : Pair.State) (a : Actor) (z : Cell) : Prop :=
  (x a.1).waiting (B.slice a.1) (resolve (B.slice a.1) (x a.1) z)

def Pending (B : Launch) (x : Pair.State) (a : Actor) : Prop :=
  ∃ z ∈ phases a.1 a.2, Ready B x a z

def Regrant {B : Launch} (v : Pair.Trace B) (d : Dispatch) : Prop :=
  ∀ a n, (∀ i, n ≤ i → Pending B (v.state i) a) →
    ∃ i, n ≤ i ∧ d i = some a

def Issues {B : Launch} (v : Pair.Trace B) (d : Dispatch) : Prop :=
  ∀ i a, d i = some a → Ready B (v.state i) a (slot d a i) →
    ((v.offer i).channel,(v.offer i).offer.site) =
      (a.1,resolve (B.slice a.1) (v.state i a.1) (slot d a i))

variable {B : Launch} {v : Pair.Trace B} {d : Dispatch} {a : Actor}
    {n t : Nat} {c : D} {k : Site}

theorem issues (steps : Follows v d) : Issues v d := by
  intro i a ticket _
  rw [steps i,select,ticket]

theorem regrant (live : Recurs d) : Regrant v d := fun a n _ => live a n

theorem bound (a : Actor) : (phases a.1 a.2).length ≤ 3 := by
  obtain ⟨c,r⟩ := a
  cases r <;> decide +revert +kernel

theorem near {xs : List Cell} {z : Cell} (mem : z ∈ xs) (t : Nat) :
    ∃ j, t ≤ j ∧ j < t + xs.length ∧ cycle xs (.instruction (.scan 0)) j = z := by
  have idx := List.idxOf_lt_length_of_mem mem
  have pos : 0 < xs.length := by omega
  have div := Nat.mod_add_div t xs.length
  have m := Nat.mod_lt t pos
  have key (q : Nat) :
      cycle xs (.instruction (.scan 0)) (xs.idxOf z + xs.length * q) = z := by
    simp [cycle,Nat.mod_eq_of_lt idx,List.getElem?_eq_getElem idx,List.getElem_idxOf idx]
  by_cases first : t % xs.length ≤ xs.idxOf z
  · exact ⟨xs.idxOf z + xs.length * (t / xs.length),by omega,by omega,key (t / xs.length)⟩
  · refine ⟨xs.idxOf z + xs.length * (t / xs.length + 1),?_,?_,key _⟩ <;>
      rw [Nat.mul_add,Nat.mul_one] <;> omega

theorem depart (go : ∃ i, n ≤ i ∧ d i = some a) :
    ∃ i, n ≤ i ∧ pc d a i = pc d a n ∧ d i = some a := by
  obtain ⟨j,le,tag⟩ := go
  have claim : pc d a j = pc d a n ∨
      ∃ i, n ≤ i ∧ pc d a i = pc d a n ∧ d i = some a := by
    clear tag
    induction le with
    | refl => exact .inl rfl
    | @step i hi ih =>
      rcases ih with eq | done
      · by_cases granted : d i = some a
        · exact .inr ⟨i,hi,eq,granted⟩
        · exact .inl (by rw [pc,ite_eq_right granted,eq])
      · exact .inr done
  exact claim.elim (fun eq => ⟨j,le,eq,tag⟩) id

theorem reach (live : Regrant v d) (want : ∀ i, n ≤ i → Pending B (v.state i) a)
    (lo : pc d a n ≤ t) : ∃ i, n ≤ i ∧ pc d a i = t ∧ d i = some a := by
  induction lo with
  | refl => exact depart (live a n want)
  | @step j _ ih =>
    obtain ⟨i,le,atJ,tag⟩ := ih
    have next : pc d a (i+1) = j+1 := by rw [pc,ite_eq_left tag,atJ]
    have h := Nat.le_succ_of_le le
    obtain ⟨r,ge,same,move⟩ := depart (live a (i+1) (fun m g => want m (Nat.le_trans h g)))
    exact ⟨r,Nat.le_trans h ge,same.trans next,move⟩

theorem visit (live : Regrant v d) (want : ∀ i, n ≤ i → Pending B (v.state i) a)
    {z : Cell} (mem : z ∈ phases a.1 a.2) :
    ∃ i, n ≤ i ∧ d i = some a ∧ slot d a i = z ∧
      pc d a i < pc d a n + (phases a.1 a.2).length := by
  obtain ⟨j,le,lt,cell⟩ := near mem (pc d a n)
  obtain ⟨i,ge,eq,tag⟩ := reach live want le
  exact ⟨i,ge,tag,by rw [slot,eq,cell],by rw [eq]; exact lt⟩

theorem bounded (step : Issues v d) (live : Regrant v d)
    (on : ∀ i, n ≤ i → (v.state i c).waiting (B.slice c) k) :
    ∃ (r : Role) (i : Nat), n ≤ i ∧ d i = some (c,r) ∧
      pc d (c,r) i < pc d (c,r) n + (phases c r).length ∧
      pc d (c,r) i < pc d (c,r) n + 3 ∧
      (v.offer i).channel = c ∧ (v.offer i).offer.site = k := by
  have nz : k ≠ .idle := by
    intro eq
    have h := on n (Nat.le_refl _)
    rw [eq] at h
    exact h
  obtain ⟨r,z,mem,decode⟩ := assigned c k nz
  have ready (i) (ge : n ≤ i) : Ready B (v.state i) (c,r) z := by
    change (v.state i c).waiting (B.slice c) (resolve (B.slice c) (v.state i c) z)
    rw [decode (B.slice c) (v.state i c) ((v.channel c).sound i) (on i ge)]
    exact on i ge
  have want (i) (ge : n ≤ i) : Pending B (v.state i) (c,r) :=
    ⟨z,mem,ready i ge⟩
  obtain ⟨i,ge,tag,atZ,lt⟩ := visit (a := (c,r)) live want mem
  have key := step i (c,r) tag (by rw [atZ]; exact ready i ge)
  change ((v.offer i).channel,(v.offer i).offer.site) =
    (c,resolve (B.slice c) (v.state i c) (slot d (c,r) i)) at key
  rw [atZ,decode (B.slice c) (v.state i c) ((v.channel c).sound i) (on i ge)] at key
  exact ⟨r,i,ge,tag,lt,Nat.lt_of_lt_of_le lt (Nat.add_le_add_left (bound (c,r)) _),Prod.mk.inj key⟩

theorem service (step : Issues v d) (live : Regrant v d) :
    ∀ c k n, (∀ i, n ≤ i → (v.state i c).waiting (B.slice c) k) →
      ∃ i, n ≤ i ∧ (v.offer i).channel = c ∧ (v.offer i).offer.site = k := by
  intro c k n on
  obtain ⟨_,i,ge,_,_,_,hit⟩ := bounded (v := v) (c := c) (k := k) (n := n) step live on
  exact ⟨i,ge,hit⟩

theorem turns (step : Issues v d) (live : Regrant v d) : Turns v (Watch.counter v) :=
  Watch.ofTicks (Watch.exactTicks.mp (service step live))

#assert_proof_axioms issues
#assert_proof_axioms regrant
#assert_proof_axioms bound
#assert_proof_axioms near
#assert_proof_axioms depart
#assert_proof_axioms reach
#assert_proof_axioms visit
#assert_proof_axioms bounded
#assert_proof_axioms service
#assert_proof_axioms turns
end Q1.OccurrenceDelivery.SourceCall.Retry.Crew.Demand
