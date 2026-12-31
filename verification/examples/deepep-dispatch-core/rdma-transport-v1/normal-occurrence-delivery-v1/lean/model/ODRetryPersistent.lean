import ODRetryRecords
import AHMark

/-! Waiting is preserved in this model until the actual site's next
attempt. There is no bound on the attempt or guarantee of its success. -/
namespace Q1.OccurrenceDelivery.SourceCall.Retry.Persistent
open Q1.Progress Q1.Progress.Output
open Q1.Progress.Extra.Fifo
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
variable {a : Input} {u : Run a} {d : D} {s : S} {r : R} {t i : Nat} {k : Site}

theorem starts (on : (u.state i).waiting a (.start s t)) (off : u.site i ≠ .start s t) :
    (u.state (i+1)).waiting a (.start s t) := by
  refine ⟨on.1,?_,((u.move i).jobs s).prior on.2.2⟩
  cases packed : ((u.state (i+1)).tx s).packed t with
  | false => rfl
  | true => exact (off (CreditBridge.packSite u s (t := t) (i := i) ⟨on.2.1,packed⟩).1).elim

theorem marks (on : (u.state i).waiting a (.mark s t d)) (off : u.site i ≠ .mark s t d) :
    (u.state (i+1)).waiting a (.mark s t d) := by
  refine ⟨on.1,((u.move i).jobs s).packed _ on.2.1,?_⟩
  intro covered
  obtain ⟨p,mem,eq,site,_⟩ := CreditBridge.markSite u d s (i := i)
    (j := a.ticket d s t) ⟨on.2.2,covered⟩
  have lookup (j : Nat) (has : j ∈ a.tokens d s) :
      (a.tokens d s)[a.ticket d s j]? = some j := by
    rw [List.getElem?_eq_getElem (a.ticket_lt has),a.lookup has]
  have idAt := lookup p mem
  rw [eq,lookup t on.1] at idAt
  rw [← Option.some.inj idAt] at site
  exact off site

theorem reader (on : (u.state i).waiting a (.receive d r)) (off : u.site i ≠ .receive d r) :
    (u.state (i+1)).waiting a (.receive d r) := by
  have stable : u.site i ≠ receiverSite d r ((u.state i).endp d r).copying := by
    simp [receiverSite,on.1,off]
  constructor
  · rw [u.next,receiverFrame _ _ _ _ _ _ stable]
    exact on.1
  have bound : taken u d r (i+1) ≤ taken u d r i := by
    apply Nat.le_of_not_lt
    intro lt
    have busy := (Q1.Progress.Output.takenAt (u := u) (d := d) (r := r)
      (i := i) (j := taken u d r i) ⟨Nat.le_refl _,lt⟩).2.1
    have empty : pending u d r i = none := on.1
    rw [empty] at busy
    contradiction
  exact Nat.lt_of_le_of_lt bound on.2

theorem carries (on : (u.state i).waiting a k) (off : u.site i ≠ k) :
    (u.state (i+1)).waiting a k := by
  cases k with
  | idle => exact False.elim on
  | start s t => exact starts on off
  | mark s t d => exact marks on off
  | submit d s =>
    have no : submitted u d s (i+1) ≤ submitted u d s i :=
      Nat.le_of_not_lt (fun lt => off ((effects u d s i).1 lt))
    exact Nat.lt_of_le_of_lt no on
  | deliver d s =>
    have no : landed u d s (i+1) ≤ landed u d s i :=
      Nat.le_of_not_lt (fun lt => off ((effects u d s i).2.1 lt).1)
    exact Nat.lt_of_le_of_lt no (Nat.lt_of_lt_of_le on ((u.mono i).link d s).sent)
  | apply d s =>
    have no : applied u d s (i+1) ≤ applied u d s i :=
      Nat.le_of_not_lt (fun lt => off ((effects u d s i).2.2 lt).1)
    exact Nat.lt_of_le_of_lt no (Nat.lt_of_lt_of_le on ((u.mono i).link d s).issued)
  | scan d =>
    rw [u.next]
    simpa only [World.advance,World.waiting,ite_eq_right off] using on
  | run d r =>
    have stable : u.site i ≠ ownerSite d r ((u.state i).endp d r).owner := by
      simpa [ownerSite,on.2] using off
    rw [u.next]
    simp only [World.waiting,World.ports,Endpoint.port,ownerFrame _ _ _ _ _ _ stable]
    exact on
  | waitCopy d r =>
    have stable : u.site i ≠ ownerSite d r ((u.state i).endp d r).owner := by
      have wait : Forward.waiting ((u.state i).endp d r).owner = true := on
      simpa [ownerSite,wait] using off
    rw [u.next]
    simp only [World.waiting,ownerFrame _ _ _ _ _ _ stable]
    exact on
  | receive d r => exact reader on off
  | finishRead d r =>
    have stable : u.site i ≠ receiverSite d r ((u.state i).endp d r).copying := by
      have busy : ((u.state i).endp d r).copying.isSome = true := on
      simpa [receiverSite,busy] using off
    rw [u.next]
    simp only [World.waiting,receiverFrame _ _ _ _ _ _ stable]
    exact on

variable {B : Launch} {v : Pair.Trace B} {c : D} {n j : Nat}

def Hit (v : Pair.Trace B) (c : D) (k : Site) (i : Nat) :=
  (v.offer i).channel = c ∧ (v.offer i).offer.site = k

theorem kept (on : (v.state i c).waiting (B.slice c) k) (off : ¬ Hit v c k i) :
    (v.state (i+1) c).waiting (B.slice c) k := by
  apply carries (u := v.channel c) on
  intro localHit
  apply off
  apply (Records.rawIff (v := v) (c := c) (i := i) on).mp
  exact (Records.localIff (u := v.channel c) (i := i) on).mpr localHit

/-- Absence of a matching event at intervening ticks is meaningful only
at this same station and while its waiting predicate holds. -/
def First (v : Pair.Trace B) (c : D) (k : Site) (n j : Nat) :=
  n ≤ j ∧ Hit v c k j ∧ Records.At (v.channel c) j k ∧
    (∀ m, n ≤ m → m ≤ j → (v.state m c).waiting (B.slice c) k) ∧
    ∀ m, n ≤ m → m < j → ¬ Hit v c k m ∧ ¬ Records.At (v.channel c) m k

theorem untilHit (on : (v.state n c).waiting (B.slice c) k)
    (le : n ≤ j) (miss : ∀ m, n ≤ m → m < j → ¬ Hit v c k m) :
    (v.state j c).waiting (B.slice c) k := by
  induction le with
  | refl => exact on
  | @step t ge ih =>
    exact kept (ih (fun m lo hi => miss m lo (Nat.lt_succ_of_lt hi))) (miss t ge (Nat.lt_succ_self _))

theorem earliest (on : (v.state n c).waiting (B.slice c) k)
    (existsHit : ∃ i, n ≤ i ∧ Hit v c k i) : ∃ j, First v c k n j := by
  have seek (a : Nat) :
      (∀ m, n ≤ m → m < a → ¬ Hit v c k m) ∨ ∃ j, First v c k n j := by
    induction a with
    | zero => exact .inl (fun _ _ lt => (Nat.not_lt_zero _ lt).elim)
    | succ a ih =>
      rcases ih with miss | yes
      · by_cases paid : n ≤ a ∧ Hit v c k a
        · have active (m) (lo : n ≤ m) (hi : m ≤ a) : (v.state m c).waiting (B.slice c) k :=
            untilHit on lo (fun l nl lm => miss l nl (Nat.lt_of_lt_of_le lm hi))
          refine .inr ⟨a,paid.1,paid.2,?_,active,?_⟩
          · exact (Records.rawIff (v := v) (c := c) (i := a)
              (active a paid.1 (Nat.le_refl _))).mpr paid.2
          intro m lo hi
          exact ⟨miss m lo hi,fun record => miss m lo hi ((Records.rawIff (v := v)
            (c := c) (i := m) (active m lo (Nat.le_of_lt hi))).mp record)⟩
        left
        intro m lo hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | earlier
        · subst m
          exact fun hit => paid ⟨lo,hit⟩
        exact miss m lo earlier
      exact .inr yes
  obtain ⟨i,lo,paid⟩ := existsHit
  exact (seek (i+1)).resolve_left (fun miss => miss i lo (Nat.lt_succ_self _) paid)

theorem unique {l : Nat} (one : First v c k n j) (two : First v c k n l) : j = l :=
  Nat.le_antisymm
    (Nat.le_of_not_lt (fun lt => (one.2.2.2.2 l two.1 lt).1 two.2.1))
    (Nat.le_of_not_lt (fun lt => (two.2.2.2.2 j one.1 lt).1 one.2.1))

theorem exactFirst (v : Pair.Trace B) :
    (∀ c k n, (∀ i, n ≤ i → (v.state i c).waiting (B.slice c) k) →
      ∃ i, n ≤ i ∧ (v.offer i).channel = c ∧ (v.offer i).offer.site = k) ↔
    ∀ c k n, (v.state n c).waiting (B.slice c) k →
      ∃ j, First v c k n j ∧ ∀ l, First v c k n l → j = l := by
  constructor
  · intro service c k n on
    have found : ∃ i, n ≤ i ∧ Hit v c k i := by
      apply Classical.byContradiction
      intro no
      apply no
      exact service c k n (fun i le => untilHit on le (fun m lo _ hit => no ⟨m,lo,hit⟩))
    obtain ⟨j,first⟩ := earliest on found
    exact ⟨j,first,fun _ => unique first⟩
  intro all c k n active
  obtain ⟨j,first,_⟩ := all c k n (active n (Nat.le_refl _))
  exact ⟨j,first.1,first.2.1⟩

#assert_proof_axioms starts
#assert_proof_axioms marks
#assert_proof_axioms reader
#assert_proof_axioms carries
#assert_proof_axioms kept
#assert_proof_axioms untilHit
#assert_proof_axioms earliest
#assert_proof_axioms unique
#assert_proof_axioms exactFirst
end Q1.OccurrenceDelivery.SourceCall.Retry.Persistent
