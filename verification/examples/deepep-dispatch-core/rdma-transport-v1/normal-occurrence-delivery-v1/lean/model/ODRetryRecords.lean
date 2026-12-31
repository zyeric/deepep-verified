import ODRetryRoster
import O1Receive
import FifoOrigin
import UseProgress

/-! Recover a raw choice from the local model at one clock tick.
A failed poll still emits a journal entry. For a waiting transport or
receiver completion the strict endpoint change is observable instead.
For issue-only instructions use the local decoded operation. -/
namespace Q1.OccurrenceDelivery.SourceCall.Retry.Records
open Q1.Progress Q1.Progress.Output
open Q1.Progress.Extra.Fifo (landed applied)
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

variable {a : Input} {u : Run a} {i : Nat} {s : S} {d : D} {r : R} {t : Nat} {k : Site}
variable {B : Launch} {v : Pair.Trace B} {c : D}

def At (u : Run a) (i : Nat) : Site → Prop
  | .start s t => ∃ obs, (u.site i).tx (u.values i) s = .start t obs
  | .mark s t d => (u.site i).tx (u.values i) s = .mark t d
  | .submit d s => ∃ x, (u.site i).wire (u.values i) d s = .submit x
  | .deliver d s => landed u d s i < landed u d s (i+1)
  | .apply d s => applied u d s i < applied u d s (i+1)
  | .scan d => (u.state (i+1)).scan d ≠ (u.state i).scan d
  | .run d r | .waitCopy d r => (u.event d r i).isSome = true
  | .receive d r => ∃ x, (u.site i).port (u.values i) d r = .receive x
  | .finishRead d r => taken u d r i < taken u d r (i+1)
  | .idle => False

theorem scanChanges {x : Scanner} (p : Ports) (o : ScanRead) (live : x.exited = false) :
    x.tick p o ≠ x := by
  intro eq
  simp only [Scanner.tick,live,Bool.false_eq_true,↓reduceIte] at eq
  by_cases small : x.cursor < 8
  · rw [dite_eq_left small] at eq
    have flags := congrArg Scanner.flags eq
    cases seen : x.flags <;> simp [seen,Scanner.observe,Scanner.visit] at flags
  · rw [dite_eq_right small] at eq
    unfold Scanner.finish at eq
    split at eq
    · exact Bool.noConfusion ((congrArg Scanner.exited eq).trans live)
    · have zero : 0 = x.cursor := congrArg Scanner.cursor eq
      omega

theorem scanIff (wait : (u.state i).waiting a (.scan d)) :
    At u i (.scan d) ↔ u.site i = .scan d := by
  change (u.state (i+1)).scan d ≠ (u.state i).scan d ↔ _
  rw [u.next i]
  simp only [World.advance]
  constructor
  · intro changed
    exact Classical.byContradiction (fun miss => changed (ite_eq_right miss))
  intro same
  rw [ite_eq_left same]
  exact scanChanges _ _ wait

theorem ownerIff (wait : (u.state i).waiting a (.run d r)) :
    At u i (.run d r) ↔ u.site i = .run d r := by
  have live : (u.owner d r i).retiredBit = false := wait.1
  have free : Forward.waiting (u.owner d r i) = false := wait.2
  change (u.event d r i).isSome = true ↔ _
  rw [u.logged]
  simp [ownerSite,free,live]

theorem copyIff (wait : (u.state i).waiting a (.waitCopy d r)) :
    At u i (.waitCopy d r) ↔ u.site i = .waitCopy d r := by
  have busy : Forward.waiting (u.owner d r i) = true := wait
  have live : (u.owner d r i).retiredBit = false := by
    cases e : (u.owner d r i).retiredBit with
    | false => rfl
    | true =>
      have phase : (u.owner d r i).phase = .retired :=
        (N9.ForwarderBatch.reached_invariant ((u.sound i).endp d r).reached).retired.mp e
      simp [Forward.waiting,phase] at busy
  change (u.event d r i).isSome = true ↔ _
  rw [u.logged]
  simp [ownerSite,busy,live]

theorem deliverIff (wait : (u.state i).waiting a (.deliver d s)) :
    At u i (.deliver d s) ↔ u.site i = .deliver d s := by
  refine ⟨fun diff => ((Extra.Fifo.effects u d s i).2.1 diff).1,?_⟩
  intro fire
  change (u.state i).tails d s < (u.state (i+1)).tails d s
  rw [u.next i,fire]
  simp only [World.advance,World.tails,Wire.pub_credit,Site.wire,and_self,ite_true]
  exact ((u.sound i).wire d s).delivery wait

theorem applyIff (wait : (u.state i).waiting a (.apply d s)) :
    At u i (.apply d s) ↔ u.site i = .apply d s := by
  refine ⟨fun diff => ((Extra.Fifo.effects u d s i).2.2 diff).1,?_⟩
  intro fire
  change (u.state i).heads s d < (u.state (i+1)).heads s d
  rw [u.next i,fire]
  simp only [World.advance,World.heads,Wire.applied_credit,Site.wire,and_self,ite_true]
  exact ((u.sound i).wire d s).application wait

theorem finishIff (wait : (u.state i).waiting a (.finishRead d r)) :
    At u i (.finishRead d r) ↔ u.site i = .finishRead d r := by
  constructor
  · intro diff
    exact (takenAt (u := u) (d := d) (r := r) (i := i)
      (j := taken u d r i) ⟨Nat.le_refl _,diff⟩).1
  intro same
  cases copy : ((u.state i).endp d r).copying with
  | none => simp [World.waiting,copy] at wait
  | some n =>
    have now := (((u.sound i).endp d r).receipt n copy).1
    change taken u d r i < taken u d r (i+1)
    unfold taken
    rw [Q1.Progress.Output.tick, same]
    simp only [Site.port,and_self,ite_true,Endpoint.tick,copy,N9.Batching.pull]
    split <;> exact now

private theorem startSite {o : D → Nat} {values : Values}
    (event : k.tx values s = .start t o) : k = .start s t := by
  cases k <;> simp [Site.tx] at event
  all_goals (try split at event) <;> simp_all

private theorem markSite {values : Values}
    (event : k.tx values s = .mark t d) : k = .mark s t d := by
  cases k <;> simp [Site.tx] at event
  all_goals (try split at event) <;> simp_all

private theorem receiveSite {z : Nat} {values : Values}
    (event : k.port values d r = .receive z) : k = .receive d r := by
  cases k <;> simp [Site.port] at event
  all_goals (try split at event) <;> simp_all

/-- Each record can be checked locally at the given tick. The waiting
premise is essential for interpreting the owner and its copy completion. -/
theorem localIff (wait : (u.state i).waiting a k) : At u i k ↔ u.site i = k := by
  cases k with
  | start s t =>
    constructor
    · rintro ⟨_,event⟩
      exact startSite event
    · intro same
      simp [At,same,Site.tx]
  | mark s t d =>
    constructor
    · exact fun event => markSite event
    · intro same
      simp [At,same,Site.tx]
  | submit d s =>
    constructor
    · rintro ⟨x,event⟩
      exact (Extra.Fifo.opSites (u.site i) (u.values i) d s).1 x event
    · intro same
      simp [At,same,Site.wire]
  | deliver d s => exact deliverIff wait
  | apply d s => exact applyIff wait
  | scan d => exact scanIff wait
  | run d r => exact ownerIff wait
  | waitCopy d r => exact copyIff wait
  | receive d r =>
    constructor
    · rintro ⟨_,event⟩
      exact receiveSite event
    · intro same
      simp [At,same,Site.port]
  | finishRead d r => exact finishIff wait
  | idle => exact False.elim wait

theorem rawIff (wait : (v.state i c).waiting (B.slice c) k) :
    At (v.channel c) i k ↔ (v.offer i).channel = c ∧ (v.offer i).offer.site = k := by
  rw [localIff (u := v.channel c) wait]
  constructor
  · intro site
    apply Extra.selected v site
    intro quiet
    rw [quiet] at wait
    exact wait
  · rintro ⟨here,same⟩
    change ((v.offer i).atChannel c).site = k
    rw [Choice.atChannel,ite_eq_left here]
    exact same

/-- Eliminate the site identity checks at cursor crossings by supplying
local records on this trace. Progress and event coverage remain inputs. -/
def Covered (v : Pair.Trace B) (p : Nat → Nat) :=
  ∀ i, p (i+1) = p i + 1 → ∀ c k,
    cycle (Pair.order B) (0,.idle) (p i) = (c,k) →
    (v.state i c).waiting (B.slice c) k → At (v.channel c) i k

theorem turnsIff {p : Nat → Nat}
    (step : ∀ i, p (i+1) = p i ∨ p (i+1) = p i + 1)
    (advance : ∀ n, (∀ i, n ≤ i → Busy v i) → ∃ i, n ≤ i ∧ p (i+1) = p i + 1) :
    Turns v p ↔ Covered v p := by
  constructor
  · intro turns j go e x atKey wait
    exact (rawIff (v := v) (i := j) (c := e) wait).mpr (turns.issue j go e x atKey wait)
  intro data
  exact ⟨step,advance,fun j go e x atKey wait =>
    (rawIff (v := v) (i := j) (c := e) wait).mp (data j go e x atKey wait)⟩

private theorem pollPhase {cfg : N9.ForwarderBatch.Inputs}
    {x y : N9.ForwarderBatch.State} {sample : Option Nat}
    (edge : N9.ForwarderBatch.Step cfg x (.pollSource s sample) y) :
    x.phase = .poll := by
  cases edge with
  | poll phase _ => exact phase

/-- This identifies the poll tick preceding the metadata access. The event
can carry no sample and need not have changed either endpoint. -/
theorem pollSourceOffer {sample : Option Nat}
    (event : (v.channel c).event d r i = some (.pollSource s sample)) :
    (v.offer i).channel = c ∧ (v.offer i).offer.site = .run d r ∧
      (v.state i c).waiting (B.slice c) (.run d r) := by
  have logged : ((v.channel c).event d r i).isSome = true := by simp [event]
  have localEvent := ((v.channel c).logged d r i).mp logged
  have phase := pollPhase ((v.channel c).emitted event)
  have wait : (v.state i c).waiting (B.slice c) (.run d r) := by
    change ((v.channel c).owner d r i).retiredBit = false ∧
      Forward.waiting ((v.channel c).owner d r i) = false
    exact ⟨localEvent.2,by simp [Forward.waiting,phase]⟩
  have raw := (rawIff (v := v) (i := i) (c := c) wait).mp logged
  exact ⟨raw.1,raw.2,wait⟩

#assert_proof_axioms scanChanges
#assert_proof_axioms scanIff
#assert_proof_axioms ownerIff
#assert_proof_axioms copyIff
#assert_proof_axioms deliverIff
#assert_proof_axioms applyIff
#assert_proof_axioms finishIff
#assert_proof_axioms localIff
#assert_proof_axioms rawIff
#assert_proof_axioms turnsIff
#assert_proof_axioms pollSourceOffer
end Q1.OccurrenceDelivery.SourceCall.Retry.Records
