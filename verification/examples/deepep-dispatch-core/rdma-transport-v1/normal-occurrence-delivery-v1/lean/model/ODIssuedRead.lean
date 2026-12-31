import ODIssuedScan

/-! An issued probe reads the actual choice. A return of zero is
fully determined by the native pre-state and the unmodified sample.
No inferred proposal, event graph, or future grant is required. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine.Sweep.Issued
open Q1.OccurrenceDelivery.SourceCall.Retry
open Q1.Progress.Evening (AtRead)
open Viability (phase blank)
open N9.CoordinatorWindow.Projected (activeLane)
open CommVerify.EventGraph (Execution)
set_option maxRecDepth 65536
set_option maxHeartbeats 5100000

variable {B : Launch} {v : Pair.Trace B} {g : Crew.Dispatch} {c d : D} {i j : Nat}
    {l : L} {r : R} {X : Execution Pulse.Node Nat}

def Raw (v : Pair.Trace B) (c d : D) (i : Nat) (r : R) (l : L) : Prop :=
  ((v.state i c).ports d r).retired = false ∨ (v.offer i).offer.sample l = some 0

def Low (X : Execution Pulse.Node Nat) (c d : D) (i : Nat) (r : R) (l : L) : Prop :=
  X.readValue (.get c (.retired d r) i l) = 0

theorem sameOffer (site : (v.channel c).site i = .scan d) :
    (v.channel c).offer i = (v.offer i).offer := by
  change ((v.offer i).atChannel c).site = .scan d at site
  change (v.offer i).atChannel c = _
  by_cases same : (v.offer i).channel = c
  · rw [Choice.atChannel,ite_eq_left same]
  simp [Choice.atChannel,same,fresh] at site

theorem rawIff (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g)
    (hit : Probe v g c d i r) (l : L) :
    (v.channel c).values i (.retired d r) l = 0 ↔ Raw v c d i r l := by
  have site := ((probeIff cold f).mp hit).1
  unfold Raw
  cases ret : ((v.state i c).ports d r).retired with
  | false =>
    have upper := Q1.Progress.Evening.Interval.upper (v.channel c) i (.retired d r) l
    change _ ≤ ((v.state i c).ports d r).retired.toNat at upper
    rw [ret] at upper
    exact ⟨fun _ => .inl rfl,fun _ => Nat.eq_zero_of_le_zero upper⟩
  | true =>
    have high : (Word.retired d r).value ((v.channel c).cut i) = 1 := by
      change ((v.state i c).ports d r).retired.toNat = 1
      rw [ret]; rfl
    rw [Q1.Progress.Evening.Interval.value ((readIff cold f l).mp hit),site,high]
    rw [sameOffer (c := c) site]
    cases (v.offer i).offer.sample l with
    | none => simp [Q1.Progress.Evening.Interval.clip,Q1.Progress.Evening.Interval.floorAt]
    | some n =>
      cases n <;> simp [Q1.Progress.Evening.Interval.clip,Q1.Progress.Evening.Interval.floorAt]

theorem lowIff (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g)
    (log : Poll.Stream v X) (hit : Probe v g c d i r) (l : L) :
    Low X c d i r l ↔ Raw v c d i r l := by
  unfold Low
  rw [log.samples c (.retired d r) i l ((readIff cold f l).mp hit)]
  exact rawIff cold f hit l

theorem nextBlank (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g)
    (hit : Probe v g c d i r) (l : L) :
    blank (reg v c d (i+1)) l = true ↔
      blank (reg v c d i) l = true ∧ ¬ Raw v c d i r l := by
  obtain ⟨cur,off⟩ := Viability.phase_here (r := r) ((pcPhase cold f hit.2.1).trans hit.2.2)
  have room : (reg v c d i).cursor < 8 := by rw [cur]; exact r.isLt
  have pos : (⟨(reg v c d i).cursor,room⟩ : R) = r := Fin.ext cur
  rw [step f hit.2.1 hit.1]
  simp only [Scanner.tick,hit.2.1,Bool.false_eq_true,↓reduceIte,room,↓reduceDIte,off,pos,
    Scanner.observe,blank,scanRead,Option.map_some,Option.getD_some,
    Option.map_none,Option.getD_none,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq]
  have h := rawIff cold f hit l
  constructor
  · exact fun a => ⟨a.1,fun bad => a.2.1 (h.mpr bad)⟩
  intro a
  exact ⟨a.1,fun bad => a.2 (h.mp bad),Bool.ne_false_iff.mp (fun bad => a.2 (.inl bad))⟩

#assert_proof_axioms rawIff
#assert_proof_axioms lowIff
#assert_proof_axioms nextBlank
#print axioms lowIff
#print axioms nextBlank
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine.Sweep.Issued
