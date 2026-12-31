import CommVerify.Transition
import CommVerify.ProofAudit

namespace JointReceiver

/-- Common two-hop TMA counters and histories used by canonical `path.supply`
and `path.output`. The landing and destination buffers belong to the caller.
A read records the actual cell, including an empty value on a bad publication. -/
structure Pipe (α : Type) where
  pullIssued : Nat := 0
  pullData : List (Option α) := []
  staged : Nat := 0
  staging : Option α := none
  pullObserved : Nat := 0
  storeIssued : Nat := 0
  storeData : List (Option α) := []
  storeWritten : Nat := 0
  readObserved : Nat := 0
  fullObserved : Nat := 0
  published : Nat := 0
  deriving Repr, DecidableEq

inductive PipeOp (α : Type) where
  | pullIssue (available : Bool)
  | pullRead (cell : Option α)
  | pullComplete
  | pullObserve
  | storeIssue (gated room : Bool)
  | storeRead
  | storeWrite
  | readObserve
  | fullObserve
  | publish
  | publishRead
  deriving Repr, DecidableEq

namespace Pipe

variable {α : Type}

def step (p : Pipe α) : PipeOp α → Option (Pipe α)
  | .pullIssue available =>
      if available = true ∧ p.pullIssued = p.pullObserved ∧
          p.pullIssued = p.staged ∧ p.staged ≤ p.readObserved then
        some { p with pullIssued := p.pullIssued + 1 }
      else none
  | .pullRead cell =>
      if p.pullData.length < p.pullIssued then
        some { p with pullData := p.pullData ++ [cell] }
      else none
  | .pullComplete =>
      if p.staged < p.pullData.length then
        some { p with staged := p.staged + 1, staging := p.pullData[p.staged]?.getD none }
      else none
  | .pullObserve =>
      if p.pullObserved < p.staged then
        some { p with pullObserved := p.pullObserved + 1 }
      else none
  | .storeIssue gated room =>
      if p.storeIssued < p.staged ∧ p.storeIssued < p.pullObserved ∧
          (gated = false ∨ (p.storeIssued = p.published ∧ p.storeIssued = p.storeWritten)) ∧ room = true then
        some { p with storeIssued := p.storeIssued + 1 }
      else none
  | .storeRead =>
      if p.storeData.length < p.storeIssued then
        some { p with storeData := p.storeData ++ [p.staging] }
      else none
  | .storeWrite =>
      if p.storeWritten < p.storeData.length then
        some { p with storeWritten := p.storeWritten + 1 }
      else none
  | .readObserve =>
      if p.readObserved < p.storeData.length then
        some { p with readObserved := p.readObserved + 1 }
      else none
  | .fullObserve =>
      if p.fullObserved < p.storeWritten ∧ p.fullObserved < p.readObserved then
        some { p with fullObserved := p.fullObserved + 1 }
      else none
  | .publish =>
      if p.published < p.fullObserved then
        some { p with published := p.published + 1 }
      else none
  | .publishRead =>
      if p.published < p.readObserved then
        some { p with published := p.published + 1 }
      else none

def Shape (p : Pipe α) : Prop :=
  p.readObserved ≤ p.storeData.length ∧ p.storeData.length ≤ p.storeIssued ∧
  p.storeIssued ≤ p.pullObserved ∧ p.pullObserved ≤ p.staged ∧
  p.staged ≤ p.pullData.length ∧ p.pullData.length ≤ p.pullIssued ∧
  p.pullIssued ≤ p.pullObserved + 1 ∧ p.pullIssued ≤ p.readObserved + 1 ∧
  p.storeWritten ≤ p.storeData.length ∧ p.fullObserved ≤ p.storeWritten ∧
  p.fullObserved ≤ p.readObserved ∧ p.published ≤ p.fullObserved

def Data (p : Pipe α) (values : Nat → Option α) : Prop :=
  (∀ q, q < p.pullData.length → p.pullData[q]? = some (values q)) ∧
  (∀ q, q < p.storeData.length → p.storeData[q]? = some (values q)) ∧
  (0 < p.staged → p.staging = values (p.staged - 1))

def ReadInput (p : Pipe α) (values : Nat → Option α) : PipeOp α → Prop
  | .pullRead cell => cell = values p.pullData.length
  | _ => True

theorem initial_shape : Shape ({} : Pipe α) := by simp [Shape]

theorem initial_data (values : Nat → Option α) : Data ({} : Pipe α) values := by
  simp [Data]

theorem shape_step {p t : Pipe α} {op : PipeOp α}
    (h : p.Shape) (edge : p.step op = some t) (full : op ≠ .publishRead) : t.Shape := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩
  cases op <;> try (exact (full rfl).elim)
  all_goals
    simp only [step] at edge
    split at edge
    next ready =>
      cases edge
      simp only [Shape, List.length_append, List.length_singleton]
      repeat' constructor <;> omega
    next _ => simp at edge

private theorem append_data {history : List (Option α)} {values : Nat → Option α}
    {value : Option α} (previous : ∀ q, q < history.length → history[q]? = some (values q))
    (next : value = values history.length) :
    ∀ q, q < (history ++ [value]).length → (history ++ [value])[q]? = some (values q) := by
  intro q hq
  by_cases known : q < history.length
  · rw [List.getElem?_append_left known]
    exact previous q known
  · have eq : q = history.length := by simp at hq; omega
    subst q
    simp [next]

theorem data_step {p t : Pipe α} {op : PipeOp α} {values : Nat → Option α}
    (shape : p.Shape) (data : p.Data values) (external : p.ReadInput values op)
    (edge : p.step op = some t) : t.Data values := by
  rcases data with ⟨pull, store, staging⟩
  cases op
  all_goals
    simp only [step] at edge
    split at edge <;> try simp at edge <;> cases edge
  all_goals first | exact ⟨pull, store, staging⟩ | skip
  · exact ⟨append_data pull external, store, staging⟩
  · rename_i ready
    refine ⟨pull, store, fun _ => ?_⟩
    have seen := pull p.staged ready
    simp [seen]
  · rename_i ready
    obtain ⟨a,b,c,d,e,f,_,h,_,_,_,_⟩ := shape
    have stageAt : p.staged - 1 = p.storeData.length := by omega
    exact ⟨pull, append_data store ((staging (by omega)).trans (congrArg values stageAt)), staging⟩

theorem data_extend {p : Pipe α} {values next : Nat → Option α}
    (shape : p.Shape) (data : p.Data values)
    (old : ∀ q, q < p.pullIssued → values q = next q) : p.Data next := by
  rcases data with ⟨pull, store, staging⟩
  rcases shape with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
  exact ⟨fun q inside => (pull q inside).trans (congrArg some (old q (by omega))),
    fun q inside => (store q inside).trans (congrArg some (old q (by omega))),
    fun positive => (staging positive).trans (old (p.staged - 1) (by omega))⟩

#assert_proof_axioms shape_step
#assert_proof_axioms data_step
#assert_proof_axioms data_extend

end Pipe
end JointReceiver
