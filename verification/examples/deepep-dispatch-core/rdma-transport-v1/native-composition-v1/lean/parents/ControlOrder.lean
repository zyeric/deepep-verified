import FifoOrigin

/-! A client of the clocked controls. These are prefix crossings, not
a read-from assertion about the particular value returned to the scanner.
This client has no model of payload, physical access or slot reuse. -/
namespace Q1.Progress.Extra.Fifo

def Cross (f : Nat → Nat) (i t : Nat) := f i ≤ t ∧ t < f (i+1)

theorem find {f : Nat → Nat} {t n : Nat} (start : f 0 = 0) (high : t < f n) :
    ∃ i, i < n ∧ Cross f i t := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases before : t < f n
    · obtain ⟨i,lt,hit⟩ := ih before
      exact ⟨i,by omega,hit⟩
    · exact ⟨n,Nat.lt_succ_self _,Nat.le_of_not_gt before,high⟩

theorem once {f : Nat → Nat} (mono : ∀ i j, i ≤ j → f i ≤ f j) {i j t : Nat}
    (hi : Cross f i t) (hj : Cross f j t) : i = j := by
  unfold Cross at *
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := mono (i+1) j h; omega
  · exact h
  · have := mono (j+1) i h; omega

variable {a : Input} (u : Run a) (d : D) (s : S) (r : R) {k t i m : Nat}

def report (j) := ((u.cut j).port d r).report s

theorem realStore (init : u.state 0 = World.initial a) (cross : Cross (report u d s r) k t) :
    u.Stores d r s k (report u d s r (k+1)) ∧
      u.site k = ownerSite d r (u.owner d r k) ∧
      ∀ j, Cross (report u d s r) j t → j = k := by
  have up : report u d s r k < report u d s r (k+1) := Nat.lt_of_le_of_lt cross.1 cross.2
  obtain ⟨p,lt,store⟩ := u.written init d r (k+1) s (Nat.ne_of_gt (Nat.lt_of_le_of_lt
    (Nat.zero_le _) up))
  have equal : p = k := by
    have to := (u.storeProperties s _ store).2.2.1
    by_cases early : p < k
    · have later := ((u.grows (show p+1 ≤ k from early)).port d r).report s
      unfold report at up
      omega
    · omega
  subst p
  have logged := (u.logged d r k).mp (by rw [store]; rfl)
  have mono (j i) (le : j ≤ i) : report u d s r j ≤ report u d s r i :=
    ((u.grows le).port d r).report s
  exact ⟨store,logged.1,fun _ next => once mono next cross⟩

structure Ticket (j t : Nat) : Prop where
  found :
    ∃ k, k < j ∧ Cross (report u d s r) k t ∧
      u.Stores d r s k (report u d s r (k+1)) ∧
      (∀ h, Cross (report u d s r) h t → h = k) ∧
      ∃ l, l < k ∧ Cross (landed u d s) l t ∧ u.site l = .deliver d s ∧
        (∀ h, Cross (landed u d s) h t → h = l) ∧
        ∃ p, p < l ∧ u.site p = .submit d s ∧ At (submitted u d s) p (landed u d s (l+1)) ∧
          ∀ h, At (submitted u d s) h (landed u d s (l+1)) → h = p

theorem ticket (init : u.state 0 = World.initial a) (issue : At (issued u d s) i m)
    (included : t < m) : Ticket u d s r i t := by
  have scan := paidByScan u d s i issue.1
  have before : t < report u d s r (i+1) :=
    Nat.lt_of_lt_of_le (show t < issued u d s (i+1) by rw [issue.2]; exact included) ((u.sound (i+1)).issued d r s)
  have start : report u d s r 0 = 0 := by simp only [report,Run.cut,init]; rfl
  obtain ⟨k,hk,cross⟩ := find start before
  obtain ⟨store,site,only⟩ := realStore u d s r init cross
  have prior : k < i := by
    by_cases eq : k = i
    · subst k; rw [scan] at site
      unfold ownerSite at site; split at site <;> contradiction
    · omega
  refine ⟨k,prior,cross,store,only,?_⟩
  have head : landed u d s 0 = 0 := by simp only [landed,init]; rfl
  have shipped : t < landed u d s (k+1) :=
    Nat.lt_of_lt_of_le cross.2 ((u.valid (k+1)).inspected d r s)
  obtain ⟨l,lt,arrival⟩ := find head shipped
  have rise : landed u d s l < landed u d s (l+1) := Nat.lt_of_le_of_lt arrival.1 arrival.2
  obtain ⟨atL,p,ordered,exactSend,sent,uniqueSend⟩ :=
    source u d s init (show At (landed u d s) l (landed u d s (l+1)) from ⟨rise,rfl⟩)
  have earlier : l < k := by
    by_cases eq : l = k
    · subst l; rw [atL] at site
      unfold ownerSite at site; split at site <;> contradiction
    · omega
  have mono (j i) (le : j ≤ i) : landed u d s j ≤ landed u d s i :=
    ((u.grows le).link d s).published
  exact ⟨l,earlier,arrival,atL,fun _ h => once mono h arrival,p,ordered,sent,exactSend,uniqueSend⟩

/-- Applied prefix m has one exact earlier issue. For each underlying
ticket and every reader, locate the report crossing, delivery crossing
and exact submission before that issue. The witnesses use the same run. -/
theorem order (init : u.state 0 = World.initial a) (rise : At (applied u d s) i m) :
    u.site i = .apply d s ∧
    ∃ j, j < i ∧ At (issued u d s) j m ∧ u.site j = .scan d ∧
      (∀ h, At (issued u d s) h m → h = j) ∧
      ∀ t, t < m → ∀ r, Ticket u d s r j t := by
  obtain ⟨act,j,lt,issue,scan,uniqueGrant⟩ := credit u d s init rise
  exact ⟨act,j,lt,issue,scan,uniqueGrant,fun _ included r => ticket u d s r init issue included⟩

#assert_proof_axioms realStore
#assert_proof_axioms ticket
#assert_proof_axioms order
end Q1.Progress.Extra.Fifo
