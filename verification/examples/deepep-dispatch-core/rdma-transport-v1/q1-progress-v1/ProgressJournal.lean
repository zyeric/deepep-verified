import ProgressChannels

/-! Relate each actual clock index to its N9 event. A failed load with
equal before/after states is retained. Interleaved unrelated attempts
and disabled instructions are erased only after recording their index. -/
namespace Q1.Progress
open N9.ForwarderBatch (Event Frame State Step Inputs CoherentAcquires)

def Endpoint.event (x : Endpoint) (a : Input) (d : D) (r : R) (pub : S → Nat) :
    PortOp → Option Event
  | .run h t => if Forward.waiting x.owner || x.owner.retiredBit then none
    else some (x.action a d r pub h t)
  | .waitCopy => if Forward.waiting x.owner then some (x.action a d r pub 0 (fun _ => 0)) else none
  | _ => none

def Records (cfg : Inputs) (x y : State) : Option Event → Prop
  | none => y = x
  | some e => Step cfg x e y ∧ e.nonRegressive x

variable {a : Input} {d : D} {r : R} {x : Endpoint} {tails : S → Nat}

theorem Endpoint.Sound.records (v : x.Sound a d r tails)
    (b : ∀ s, tails s ≤ a.total d s) (op : PortOp) :
    Records (a.cfg d r) x.owner (x.tick a d r tails op).owner (x.event a d r tails op) := by
  cases op with
  | rest => rfl
  | run h t =>
    simp only [event,tick]; split
    · rfl
    · rename_i enabled
      apply v.emits b
      intro stop
      exact enabled (by simp [(N9.ForwarderBatch.reached_invariant v.reached).retired.mpr stop])
  | waitCopy =>
    simp only [event,tick]; split
    · rename_i waiting
      apply v.emits b
      intro stop
      simp [Forward.waiting,stop] at waiting
    · rfl
  | receive | finishRead => simp only [event,tick]; split <;> rfl

namespace Run
variable (u : Run a)

def owner (d : D) (r : R) (i : Nat) := ((u.state i).endp d r).owner

def event (d : D) (r : R) (i : Nat) : Option Event :=
  ((u.state i).endp d r).event a d r ((u.state i).tails d) ((u.site i).port (u.values i) d r)

def entry (d : D) (r : R) (i : Nat) : Option Frame :=
  (u.event d r i).map fun e => ⟨u.owner d r i,e,u.owner d r (i+1)⟩

def journal (d : D) (r : R) (n : Nat) := (List.range n).filterMap (u.entry d r)

theorem records (d r i) :
    Records (a.cfg d r) (u.owner d r i) (u.owner d r (i+1)) (u.event d r i) := by
  unfold owner
  rw [u.next i]
  exact ((u.sound i).endp d r).records ((u.sound i).tailBound d) _

/-- Exact enabled-site test. Equality of the two world snapshots is
neither necessary nor sufficient for filtering a polling occurrence. -/
theorem logged (d r i) : (u.event d r i).isSome = true ↔
    u.site i = ownerSite d r (u.owner d r i) ∧ (u.owner d r i).retiredBit = false := by
  have ok := N9.ForwarderBatch.reached_invariant ((u.sound i).endp d r).reached
  cases live : (u.owner d r i).retiredBit with
  | true =>
    have off : Forward.waiting (u.owner d r i) = false := by
      simp [owner,Forward.waiting,ok.retired.mp live]
    unfold owner at live off
    cases uSite : u.site i <;>
      simp only [event,uSite,Site.port] <;> (try split) <;> simp [Endpoint.event,live,off]
  | false =>
    unfold owner at live
    cases uSite : u.site i <;> cases wait : Forward.waiting ((u.state i).endp d r).owner <;>
      simp only [event,uSite,Site.port] <;> (try split) <;>
      simp [Endpoint.event,ownerSite,owner,live,wait] <;> simp_all

theorem occurrence (d r n) (f : Frame) :
    f ∈ u.journal d r n ↔ ∃ i, i < n ∧
      u.event d r i = some f.action ∧ f.before = u.owner d r i ∧ f.after = u.owner d r (i+1) := by
  simp only [journal,List.mem_filterMap,List.mem_range,entry,Option.map_eq_some_iff]
  constructor
  · rintro ⟨i,lt,e,hit,rfl⟩
    exact ⟨i,lt,hit,rfl,rfl⟩
  · rintro ⟨i,lt,hit,before,after⟩
    exact ⟨i,lt,_,hit,by rw [← before,← after]⟩

def History (cfg : Inputs) (x : State) (frames : List Frame) :=
  N9.ForwarderBatch.Run cfg x frames ∧ CoherentAcquires frames

/-- Every coherent earlier history through the given prefix extends by
these exact actions. No new choice of batches, values or completion. -/
theorem appendJournal (d r) {prior} (prefixRun : History (a.cfg d r) (u.owner d r 0) prior) (n) :
    History (a.cfg d r) (u.owner d r n) (prior ++ u.journal d r n) := by
  induction n with
  | zero => simpa [journal] using prefixRun
  | succ i ih =>
    have edge := u.records d r i
    have more : u.journal d r (i+1) = u.journal d r i ++ (u.entry d r i).toList := by
      simp [journal,List.range_succ,List.filterMap_append,List.filterMap_cons]
      cases u.entry d r i <;> rfl
    rw [more,← List.append_assoc]
    cases hit : u.event d r i with
    | none =>
      rw [hit] at edge
      have eq : u.owner d r (i+1) = u.owner d r i := edge
      simpa [entry,hit,eq] using ih
    | some e =>
      rw [hit] at edge
      simp only [Records] at edge
      simp only [entry,hit,Option.map_some,Option.toList_some]
      exact ⟨ih.1.append edge.1,Forward.monotone_acquires ih.1 ih.2 edge.2 _⟩

theorem priorExists (d r) :
    ∃ prior, ∀ n, History (a.cfg d r) (u.owner d r n) (prior ++ u.journal d r n) := by
  obtain ⟨_,run,coherent⟩ := ((u.sound 0).endp d r).history
  exact ⟨_,u.appendJournal d r ⟨run,coherent⟩⟩

theorem fromInitial (init : u.state 0 = World.initial a) (d r n) :
    History (a.cfg d r) (u.owner d r n) (u.journal d r n) := by
  have empty : History (a.cfg d r) (u.owner d r 0) [] := by
    rw [owner,init]; exact ⟨.initial,fun _ => .nil⟩
  simpa using u.appendJournal d r empty n

#assert_proof_axioms logged
#assert_proof_axioms occurrence
#assert_proof_axioms priorExists
#assert_proof_axioms fromInitial
end Run
end Q1.Progress
