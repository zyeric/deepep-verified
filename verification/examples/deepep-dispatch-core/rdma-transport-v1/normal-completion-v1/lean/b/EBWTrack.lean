import EBWBase

/-! A successful offer may be reused across visits to the other source.
Only an exhausted source can read a replacement offer. The suffix law
tracks the current, possibly unfinished prefix, then closes on retirement. -/
namespace Q1.Progress.Output.Evening.Walk
open CommVerify.DeepEP.Normal
open N9.ForwarderBatch (Event State Step Inputs Owner)

variable {cfg : Inputs} {x y : State} {e : Event} {old : S → Nat}
variable {a : Input} {u : Run a} {n : Nat}

def Retains (x : State) (old : S → Nat) :=
  ∀ s, x.rdmaHead s < old s → x.rdmaTail s = old s

private theorem carry (h : Retains x old) (edge : Step cfg x e y) :
    Retains y (remember old x (some e)) := by
  cases edge with
  | @poll sample _ admitted =>
    intro s lt
    change x.rdmaHead s < old s at lt
    change (x.polled sample).rdmaTail s = old s
    by_cases same : s = x.candidate
    · subst s
      cases sample with
      | none => simpa [State.polled,State.polledTail] using h _ lt
      | some tail =>
        have empty : x.rdmaHead x.candidate = x.rdmaTail x.candidate := admitted.1.2
        exact (Nat.ne_of_lt lt (empty.trans (h _ lt))).elim
    · simpa [State.polled,same] using h _ lt
  | @report b _ _ =>
    intro s lt
    by_cases same : s = b.source
    · subst s
      simp [State.reported,remember,Owner.report]
    · simp [State.reported,remember,Owner.report,same] at lt ⊢
      exact h s lt
  | outer | readNvlHead | room | inspect | skip | copy | waited | publish | retire => exact h

theorem retained (u : Run a) (d r i) :
    Retains (u.owner d r i) (prevUpper u d r i) := by
  induction i with
  | zero => exact fun _ lt => (Nat.not_lt_zero _ lt).elim
  | succ i ih =>
    rw [prevUpper]
    cases hit : u.event d r i with
    | none => rw [u.ignored hit]; exact ih
    | some e => exact carry ih (u.emitted hit)

private theorem scanStep (h : Retains x old) (edge : Step cfg x e y)
    (s : S) (m : Nat) (rest : Chain.Log) :
    Chain.track s m (x.rdmaHead s) (old s) ((readBatch old x (some e)).toList ++ rest) =
      Chain.track s m (y.rdmaHead s) (remember old x (some e) s) rest := by
  cases edge with
  | @report b _ _ =>
    by_cases same : s = b.source
    · subst s
      by_cases reuse : x.rdmaHead b.source < old b.source
      · have sameTail := h _ reuse
        simp [readBatch,row,Owner.report,Chain.track,State.reported,remember,reuse,sameTail]
      · simp [readBatch,row,Owner.report,Chain.track,State.reported,remember,reuse]
    · simp [readBatch,row,Owner.report,Chain.track,State.reported,remember,same,Ne.symm same]
  | outer | readNvlHead | room | poll | inspect | skip | copy | waited | publish | retire => rfl

theorem trackPrefix (cold : u.state 0 = World.initial a) (d r s n m) (rest : Chain.Log) :
    Chain.track s m 0 0 (batches u d r n ++ rest) =
      Chain.track s m ((u.owner d r n).rdmaHead s) (prevUpper u d r n s) rest := by
  induction n generalizing rest with
  | zero => rw [Run.owner,cold]; rfl
  | succ n ih =>
    rw [append,List.append_assoc,ih,prevUpper,batchAt]
    cases hit : u.event d r n with
    | none => rw [u.ignored hit]; rfl
    | some e => exact scanStep (retained u d r n) (u.emitted hit) s m rest

theorem completeTrack (cold : u.state 0 = World.initial a)
    (done : Complete a (u.cut n)) (d r s) :
    Chain.track s (a.total d s) 0 0 (batches u d r n) = true := by
  have endAt : (u.owner d r n).rdmaHead s = a.total d s := done.reports d r s
  have h := trackPrefix cold d r s n (a.total d s) []
  simpa [Chain.track,endAt] using h

#assert_proof_axioms retained
#assert_proof_axioms trackPrefix
#assert_proof_axioms completeTrack
#print axioms trackPrefix
end Q1.Progress.Output.Evening.Walk
