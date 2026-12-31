import AHBase
import ScalarPoll

/-! Reservation, observation and marking are separate. The receipt for a
cached sample is the last real poll of that lane even if it returned the
same number as the previous poll. -/
namespace Q1.Progress.CreditBridge
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open Extra.Fifo

variable {a : Input} (u : Run a) (d : D) (s : S) (w : W) {t i n v : Nat}

def Pack (t i : Nat) :=
  ((u.state i).tx s).packed t = false ∧ ((u.state (i+1)).tx s).packed t = true

def Mark (i j : Nat) :=
  ¬covered (u.state i) d s j ∧ covered (u.state (i+1)) d s j

def observed (i : Nat) := ((u.state i).tx s).cache d w

def Request (i : Nat) :=
  ∃ t, u.site i = .start s t ∧ Input.warp t = w ∧
    (u.state i).waiting a (.start s t) ∧ t ∈ a.tokens d s ∧
    observed u d s w i + 4 ≤ a.ticket d s t

def Sampled (i v : Nat) :=
  Request u d s w i ∧
  (u.state i).asks a (activeLane d) (u.site i) = some (.credit d s) ∧
  u.values i (.credit d s) (activeLane d) = v ∧
  v ≤ applied u d s i ∧ observed u d s w (i+1) = v

def CacheOrigin (n v : Nat) :=
  ∃ i, i < n ∧ Sampled u d s w i v ∧
    (∀ k, i < k → k < n → ¬ Request u d s w k) ∧
    (∀ k, i < k → k ≤ n → observed u d s w k = v)

theorem packSite (pack : Pack u s t i) :
    u.site i = .start s t ∧ (u.state i).waiting a (.start s t) ∧
    ∀ d, t ∈ a.tokens d s → a.ticket d s t < observed u d s (Input.warp t) (i+1) + 4 := by
  obtain ⟨off,on⟩ := pack
  have changed (k : Site) (read : Values)
      (yes : (((u.state i).advance a k read).tx s).packed t = true) :
      k = .start s t ∧ (u.state i).waiting a (.start s t) ∧
      ∀ d, t ∈ a.tokens d s → a.ticket d s t <
        (((u.state i).advance a k read).tx s).cache d (Input.warp t) + 4 := by
    cases k with
    | start p j =>
      by_cases eq : p = s
      · subst p
        simp only [World.advance,Site.tx,ite_true,Tx.attempt] at yes ⊢
        split at yes
        · rename_i active
          rw [ite_eq_left active]
          by_cases same : t = j
          · subst j
            have ready := of_decide_eq_true (by simpa only [Tx.reserve,ite_true] using yes :
              decide (Tx.fits a s t (((u.state i).tx s).sample a s ((u.state i).heads s) t
                (fun d => read (.credit d s) (activeLane d)))) = true)
            exact ⟨rfl,active,fun d hit => by simpa only [Tx.reserve,ite_true] using ready d hit⟩
          · simp [Tx.reserve,same,off] at yes
        · exact (Bool.false_ne_true (off.symm.trans yes)).elim
      · simp [World.advance,Site.tx,eq,Tx.attempt,off] at yes
    | mark p j e =>
      by_cases eq : p = s
      · subst p
        simp only [World.advance,Site.tx,ite_true,Tx.attempt] at yes
        split at yes <;> exact (Bool.false_ne_true (off.symm.trans yes)).elim
      · simp [World.advance,Site.tx,eq,Tx.attempt,off] at yes
    | _ => simp [World.advance,Site.tx,Tx.attempt,off] at yes
  rw [u.next] at on
  obtain ⟨site,ready,fits⟩ := changed _ _ on
  exact ⟨site,ready,fun d hit => by rw [observed,u.next]; exact fits d hit⟩

theorem packBefore (init : u.state 0 = World.initial a)
    (on : ((u.state n).tx s).packed t = true) : ∃ i, i < n ∧ Pack u s t i := by
  induction n with
  | zero => rw [init] at on; contradiction
  | succ n ih =>
    cases off : ((u.state n).tx s).packed t with
    | false => exact ⟨n,Nat.lt_succ_self n,off,on⟩
    | true => obtain ⟨i,lt,yes⟩ := ih off; exact ⟨i,by omega,yes⟩

theorem valueBound (u : Run a) (i : Nat) (word : Word) (l : L) :
    u.values i word l ≤ word.value (u.cut i) := by
  simp only [Run.values,Run.cut,World.values]
  split
  · split <;> omega
  exact Nat.le_refl _

theorem sampled (req : Request u d s w i) :
    Sampled u d s w i (observed u d s w (i+1)) := by
  obtain ⟨t,site,rfl,ready,hit,need⟩ := req
  have asked := (Extra.Admit.demand ready hit).mpr (Nat.not_lt.mpr need)
  have read : u.values i (.credit d s) (activeLane d) ≤ (u.state i).heads s d :=
    valueBound u i (.credit d s) _
  have active : t < a.count s ∧ ((u.state i).tx s).packed t = false ∧
      ((u.state i).tx s).prior a s t := ready
  have test : t ∈ a.tokens d s ∧ ((u.state i).tx s).cache d (Input.warp t) + 4 ≤
      a.ticket d s t := ⟨hit,need⟩
  have eq : observed u d s (Input.warp t) (i+1) = u.values i (.credit d s) (activeLane d) := by
    rw [observed,u.next,site]
    simp only [World.advance,Site.tx,ite_true,Tx.attempt,ite_eq_left active,
      Tx.reserve,Tx.sample,ite_eq_left test,Nat.min_eq_left read]
  exact ⟨⟨t,site,rfl,ready,hit,need⟩,site ▸ asked,eq.symm,Nat.le_trans (Nat.le_of_eq eq) read,rfl⟩

theorem cacheFrame (off : ¬ Request u d s w i) :
    observed u d s w (i+1) = observed u d s w i := by
  rw [observed,observed,u.next]
  cases k : u.site i with
  | start p t =>
    by_cases eq : p = s
    · subst p
      simp only [World.advance,Site.tx,ite_true,Tx.attempt]
      split
      · rename_i active
        simp only [Tx.reserve]
        by_cases same : w = Input.warp t
        · subst w
          have no : ¬ (t ∈ a.tokens d s ∧ ((u.state i).tx s).cache d (Input.warp t) + 4 ≤
              a.ticket d s t) :=
            fun h => off ⟨t,k,rfl,active,h⟩
          simp only [ite_true,Tx.sample,ite_eq_right no]
        · simp only [ite_eq_right same]
      · rfl
    · simp [World.advance,Site.tx,Tx.attempt,eq]
  | mark p t e =>
    by_cases eq : p = s
    · subst p
      simp only [World.advance,Site.tx,ite_true,Tx.attempt]
      split <;> rfl
    · simp [World.advance,Site.tx,Tx.attempt,eq]
  | _ => rfl

theorem origin (init : u.state 0 = World.initial a)
    (high : 0 < observed u d s w n) : CacheOrigin u d s w n (observed u d s w n) := by
  induction n with
  | zero =>
    unfold observed at high
    rw [init] at high
    exact (Nat.lt_irrefl 0 high).elim
  | succ n ih =>
    by_cases req : Request u d s w n
    · refine ⟨n,Nat.lt_succ_self n,sampled u d s w req,fun _ _ _ => by omega,?_⟩
      intro k lo hi; rw [show k = n+1 by omega]
    · have frame := cacheFrame u d s w req
      rw [frame] at high ⊢
      obtain ⟨i,lt,yes,last,same⟩ := ih high
      refine ⟨i,by omega,yes,?_,?_⟩
      · intro k lo hi
        by_cases eq : k = n
        · subst k; exact req
        exact last k lo (by omega)
      · intro k lo hi
        by_cases eq : k = n+1
        · subst k; exact frame
        exact same k lo (by omega)

#assert_proof_axioms packSite
#assert_proof_axioms origin
end Q1.Progress.CreditBridge
