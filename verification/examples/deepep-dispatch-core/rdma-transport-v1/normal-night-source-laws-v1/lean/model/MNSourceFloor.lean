import MNSource
import BEvents
import PollRequest
import O1Receive

/-! Acquire floors are initialized at zero or inherited from an earlier
response on the same word. This proof uses the raw run and its actual
owner and receiver steps. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open CommVerify.DeepEP.Normal
open Q1.Progress.Evening (AtRead)
open Q1.Progress.Evening.Interval (floorAt)
open N9.ForwarderBatch (State Step Inputs Event)
open N9.CoordinatorWindow.Projected (activeLane)

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

variable {a : Input} {u : Run a} {i m : Nat} {d : D}
  {r : R} {s : S} {w : Word} {l : L}

def EarlierSources (u : Run a) (i : Nat) : Prop :=
  ∀ j, j < i → ∀ w l, SeenValue u j w (u.values j w l)

private theorem rdmaCarry {cfg : Inputs} {before after : State} {e : Event}
    (edge : Step cfg before e after) (s : S) :
    after.rdmaTail s = before.rdmaTail s ∨
      ∃ m, e = .pollSource s (some m) ∧ after.rdmaTail s = m := by
  cases edge with
  | @poll sample phase admitted =>
    by_cases source : s = before.candidate
    · subst s
      cases sample with
      | none => exact .inl (by simp [State.polled,State.polledTail])
      | some m => exact .inr ⟨m,rfl,by simp [State.polled,State.polledTail]⟩
    · exact .inl (by simp [State.polled,source])
  | outer | readNvlHead | room | inspect | skip | copy | waited | report | publish | retire =>
    exact .inl rfl

private theorem pollShape {cfg : Inputs} {before after : State}
    (edge : Step cfg before (.pollSource s (some m)) after) :
    before.phase = .poll := by
  cases edge with
  | poll phase _ => exact phase

theorem recordedPollValue (hit : u.event d r i = some (.pollSource s (some m))) :
    m = u.values i (.published d s) (activeLane s) := by
  have phase := pollShape (u.emitted hit)
  have enabled := (u.logged d r i).mp (by rw [hit]; rfl)
  have site : u.site i = .run d r := by
    simpa [ownerSite,Forward.waiting,phase] using enabled.1
  have waits : Forward.waiting ((u.state i).endp d r).owner = false := by
    change Forward.waiting (u.owner d r i) = false
    simp [Forward.waiting,phase]
  have live : ((u.state i).endp d r).owner.retiredBit = false := enabled.2
  have action :
      Forward.action (a.cfg d r) (u.owner d r i)
        (min (u.values i (.nvlHead d r) 0) ((u.state i).endp d r).window.head)
        (fun t => max ((u.owner d r i).rdmaTail t)
          (min (u.values i (.published d t) (activeLane t)) ((u.state i).tails d t))) =
        .pollSource s (some m) := by
    simpa [Run.event,site,Site.port,Endpoint.event,waits,live,Endpoint.action,Run.owner] using hit
  have eq := Native.sampled _ _ _ _ action
  have offer : u.offer i = ⟨.run d r,(u.offer i).sample⟩ := by
    cases shape : u.offer i with
    | mk k values =>
      have same : k = .run d r := by simpa [Run.site,shape] using site
      simp [same]
  have bound := World.rdmaAcquire (u.sound i) d r s (u.offer i).sample
  rw [← offer] at bound
  change (u.owner d r i).rdmaTail s ≤ u.values i (.published d s) (activeLane s) ∧
    u.values i (.published d s) (activeLane s) ≤ (u.state i).tails d s at bound
  exact eq.trans (by rw [Nat.min_eq_left bound.2,Nat.max_eq_right bound.1])

theorem cachedTailSeen (cold : u.state 0 = World.initial a)
    (prior : EarlierSources u i) (d : D) (r : R) (s : S) :
    SeenValue u i (.published d s) ((u.owner d r i).rdmaTail s) := by
  induction i with
  | zero =>
    have zero : (u.owner d r 0).rdmaTail s = 0 := by rw [Run.owner,cold]; rfl
    rw [zero]
    exact seenInitial cold
  | succ k ih =>
    have seen := ih (fun j lt => prior j (Nat.lt_trans lt (Nat.lt_succ_self _)))
    cases hit : u.event d r k with
    | none =>
      rw [u.ignored hit]
      exact seen.extend (Nat.le_succ _)
    | some e =>
      rcases rdmaCarry (u.emitted hit) s with same | ⟨m,tag,value⟩
      · rw [same]
        exact seen.extend (Nat.le_succ _)
      · rw [value,recordedPollValue (hit.trans (congrArg some tag))]
        exact (prior k (Nat.lt_succ_self _) (.published d s) (activeLane s)).extend (Nat.le_succ _)

theorem takenTailSeen (cold : u.state 0 = World.initial a)
    (prior : EarlierSources u i) (d : D) (r : R) :
    SeenValue u i (.nvlTail d r) (Output.taken u d r i) := by
  induction i with
  | zero =>
    have zero : Output.taken u d r 0 = 0 := by rw [Output.taken,cold]; rfl
    rw [zero]
    exact seenInitial cold
  | succ k ih =>
    by_cases same : Output.taken u d r (k+1) = Output.taken u d r k
    · rw [same]
      exact (ih (fun j lt => prior j (Nat.lt_trans lt (Nat.lt_succ_self _)))).extend (Nat.le_succ _)
    · have inc := Output.takenMono u d r k (k+1) (Nat.le_succ _)
      have rise := Nat.lt_of_le_of_ne inc (Ne.symm same)
      have crossed : Extra.Fifo.Cross (Output.taken u d r) k (Output.taken u d r k) :=
        ⟨Nat.le_refl _,rise⟩
      obtain ⟨_,pending,_⟩ := Output.takenAt crossed
      obtain ⟨j,earlier,request,_⟩ := Output.earlierRequest cold pending
      have upper : u.values j (.nvlTail d r) 0 ≤ Output.posted u d r j :=
        Nat.le_trans (Q1.Progress.Evening.Interval.upper u j (.nvlTail d r) 0)
          (Nat.le_of_eq ((u.sound j).endp d r).equal)
      rw [request.value,Nat.min_eq_left upper]
      exact (prior j (Nat.lt_trans earlier (Nat.lt_succ_self _)) (.nvlTail d r) 0).extend
        (Nat.le_trans (Nat.le_of_lt earlier) (Nat.le_succ _))

theorem floorSeen (cold : u.state 0 = World.initial a)
    (prior : EarlierSources u i) (ask : AtRead u i w l) :
    SeenValue u i w (floorAt (u.state i) (u.site i) w) := by
  unfold AtRead at ask
  cases site : u.site i <;> cases w <;> simp only [floorAt]
  all_goals try exact seenInitial cold
  case run.published d r e s =>
    have query := (Extra.Poll.asks (a := a) (d := d) (r := r)
      (w := .published e s) (l := l) (u.state i)).mp
      (by simpa only [site] using ask)
    rcases query with ⟨_,_,_,impossible⟩ | ⟨_,_,_,name⟩
    · contradiction
    · have eq := (Word.published.inj name).1
      subst e
      exact cachedTailSeen cold prior d r s
  case receive.nvlTail d r e t =>
    simp only [site] at ask
    simp only [World.asks] at ask
    split at ask
    · obtain ⟨rfl,rfl⟩ := Word.nvlTail.inj (Option.some.inj ask)
      exact takenTailSeen cold prior _ _
    · contradiction

#assert_proof_axioms recordedPollValue
#assert_proof_axioms cachedTailSeen
#assert_proof_axioms takenTailSeen
#assert_proof_axioms floorSeen
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
