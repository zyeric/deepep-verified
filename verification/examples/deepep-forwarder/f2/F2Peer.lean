import F2Window

/-! Optional second lifecycle. Track one peer output of an actual
forwarder lane in addition to a source-column prefix. Every receive
denotes successful completion of a contiguous range in the abstract
batch protocol. It is a separate action, with no progress assumption. -/
namespace ForwardCredit.Peer
open CommVerify CommVerify.Readers
open N9.Batching (Policy Ring empty pull push)

structure Pair (n : Nat) where
  input : State n
  output : Ring

inductive Role (n : Nat)
  | upstream (op : Action n)
  | receive (done : Nat)

variable {n : Nat}
abbrev Record (n : Nat) := Reuse.Frame (Pair n) (Role n)

structure Layout (g : Spec n) (r : Fin n) (p : Policy) : Prop where
  valid : Valid g
  threshold : p.valid
  cap : (g.lane r).nvlCapacity = 4
  chunk : (g.lane r).nvlChunk = 2
  total : p.total = Nvl.rows (g.lane r)
  signals : p.skipEmpty = false

def Announce (r : Fin n) (p : Policy) (u : Ring) : Action n → Ring
  | .reader j (.publishNvl tail) => if j = r then push p u (tail-u.tail) else u
  | _ => u

/-- Only a real head load is constrained. The sample may be an
interval value and can lag a previous load. -/
def Supply (r : Fin n) (u : Ring) : Action n → Prop
  | .reader j (.readNvlHead h) => j = r → h ≤ u.head
  | _ => True

inductive Act (g : Spec n) (r : Fin n) (p : Policy) : Pair n → Role n → Pair n → Prop where
  | upstream {a b x u} (edge : Step g a x b) (ack : Supply r u x) :
    Act g r p ⟨a,u⟩ (.upstream x) ⟨b,Announce r p u x⟩
  | receive {a : State n} {u : Ring} {done : Nat}
      (positive : u.done < done) (available : done ≤ u.tail) :
    Act g r p ⟨a,u⟩ (.receive done) ⟨{a with now := a.now+1},pull p u done⟩

abbrev Prefix (g : Spec n) (r : Fin n) (p : Policy) :=
  Reuse.Trace (Act g r p) ⟨initial g,empty⟩

def inputFrame (a : Record n) : Frame n :=
  ⟨a.before.input,match a.action with | .upstream op => op | .receive _ => .idle,a.after.input⟩

variable {g : Spec n} {r : Fin n} {p : Policy} {s t : Pair n} {fs : List (Record n)}

theorem project (run : Prefix g r p s fs) : Run g s.input (fs.map inputFrame) := by
  induction run with
  | initial => exact .initial
  | append _ edge ih =>
    rw [List.map_append]
    cases edge with
    | upstream step _ => exact ih.append step
    | receive => exact ih.append .idle

structure Aligned (r : Fin n) (p : Policy) (s : Pair n) : Prop where
  recorded : Reachable (N9.Batching.Step p) empty s.output
  tail : s.output.tail = (s.input.lane r).nvlPublished
  head : (s.input.lane r).nvlHead ≤ s.output.head

private theorem forward {a b : State n} {x : Action n} {u : Ring}
    (layout : Layout g r p) (prior : Reached g a) (ok : Aligned r p ⟨a,u⟩)
    (step : Step g a x b) (ack : Supply r u x) :
    Aligned r p ⟨b,Announce r p u x⟩ := by
  obtain ⟨reach,tail,head⟩ := ok
  cases step with
  | @reader j e v localEdge _ =>
    by_cases same : j = r
    · subst j
      have loop := (invariant layout.valid prior).localRun r
      cases localEdge with
      | publish phase =>
        have issued := Nvl.send loop (layout.valid.well r) phase layout.cap layout.chunk p u
          layout.total layout.signals tail head
        simp only [Announce,↓reduceIte]
        rw [show u.tail = (a.lane r).nvlPublished from tail]
        exact ⟨reach.step issued.1,by simpa [State.forward] using issued.2.1,by
          simpa [State.forward,push] using head⟩
      | readNvlHead =>
        exact ⟨reach,by simpa [State.forward,Announce] using tail,by
          simpa [State.forward,Announce] using ack rfl⟩
      | _ =>
        exact ⟨reach,by simp only [State.forward,Announce,Completion.bind_same]; exact tail,
          by simp only [State.forward,Announce,Completion.bind_same]; exact head⟩
    have fixed : Announce r p u (.reader j e) = u := by cases e <;> simp [Announce,same]
    rw [fixed]
    exact ⟨reach,by simpa [State.forward,Ne.symm same] using tail,
      by simpa [State.forward,Ne.symm same] using head⟩
  | _ => exact ⟨reach,tail,head⟩

theorem align (layout : Layout g r p) (run : Prefix g r p s fs) : Aligned r p s := by
  induction run with
  | initial => exact ⟨.initial,rfl,Nat.le_refl _⟩
  | append prior edge ih =>
    cases edge with
    | upstream step ack => exact forward layout (project prior).reachable ih step ack
    | @receive a u done positive available =>
      have back := (N9.Batching.reachable layout.threshold ih.recorded).returned
      refine ⟨ih.recorded.step (.receive positive available),?_,?_⟩
      · change (pull p u done).tail = _
        unfold pull
        split <;> exact ih.tail
      · have head : (a.lane r).nvlHead ≤ u.head := ih.head
        change (a.lane r).nvlHead ≤ (pull p u done).head
        have bound : u.head ≤ u.done := back
        unfold pull
        split <;> simp <;> omega

theorem safe (layout : Layout g r p) (run : Prefix g r p s fs) :
    N9.Batching.Sound p s.output ∧
    (s.input.lane r).nvlHead ≤ s.output.head ∧
    s.output.head ≤ s.output.done ∧ s.output.done ≤ (s.input.lane r).nvlPublished ∧
    s.output.tail = (s.input.lane r).nvlPublished := by
  have link := align layout run
  have inv := N9.Batching.reachable layout.threshold link.recorded
  exact ⟨inv,link.head,inv.returned,link.tail ▸ inv.observed,link.tail⟩

#assert_proof_axioms project
#assert_proof_axioms align
#assert_proof_axioms safe
end ForwardCredit.Peer
