import F2Joint
import F2Return

/-! Synchronized projections for both input columns and every NVL
output. Receive completion is an explicit action. Each source prefix
and each peer prefix has exactly one frame per global step. -/
namespace ForwardCredit.Pipeline
open CommVerify CommVerify.Readers
open N9.Batching (Policy Ring empty pull)
open N9.ForwarderBatch (Source)

structure Model (n : Nat) where
  input : Joint.System n
  output : Fin n → Ring

inductive Op (n : Nat)
  | senders (a : Joint.Label n)
  | receive (r : Fin n) (done : Nat)

variable {n : Nat}
abbrev Policies (n : Nat) := Fin n → Policy
abbrev Record (n : Nat) := Reuse.Frame (Model n) (Op n)

def Valid (d : Joint.Link n) (p : Policies n) :=
  d.Valid ∧ ∀ r, Peer.Layout (d.column 0) r (p r)

def tick (s : Joint.System n) : Joint.System n :=
  fun src => {s src with now := (s src).now+1}

def reply (p : Policies n) (s : Model n) (r : Fin n) (k : Nat) : Model n :=
  ⟨tick s.input,Completion.bind s.output r (pull (p r) (s.output r) k)⟩

inductive Act (d : Joint.Link n) (p : Policies n) : Model n → Op n → Model n → Prop
  | senders {s : Model n} {a t}
      (move : Joint.Act d s.input a t)
      (supply : ∀ r, Peer.Supply r (s.output r) (a 0)) :
      Act d p s (.senders a) ⟨t,fun r => Peer.Announce r (p r) (s.output r) (a 0)⟩
  | receive {s : Model n} {r k}
      (positive : (s.output r).done < k) (available : k ≤ (s.output r).tail) :
      Act d p s (.receive r k) (reply p s r k)

abbrev Prefix (d : Joint.Link n) (p : Policies n) :=
  Reuse.Trace (Act d p) ⟨Joint.startAt d,fun _ => empty⟩

def joint : Op n → Joint.Label n
  | .senders a => a
  | .receive _ _ => fun _ => .idle

def localOp (r : Fin n) : Op n → Peer.Role n
  | .senders a => .upstream (a 0)
  | .receive j k => if r = j then .receive k else .upstream .idle

def pair (s : Model n) (r : Fin n) : Peer.Pair n := ⟨s.input 0,s.output r⟩
def toJoint (a : Record n) : Joint.PairFrame n := ⟨a.before.input,joint a.action,a.after.input⟩
def toPair (r : Fin n) (a : Record n) : Peer.Record n :=
  ⟨pair a.before r,localOp r a.action,pair a.after r⟩

variable {d : Joint.Link n} {p : Policies n} {s t : Model n} {a : Op n} {fs : List (Record n)}

theorem forward (edge : Act d p s a t) : Joint.Act d s.input (joint a) t.input := by
  cases edge with
  | senders step _ => exact step
  | receive =>
    have h := Joint.Act.side (d:=d) (s:=s.input) (col:=0) Step.idle (by simp)
    have same : (fun src => if src = 0 then tick s.input 0 else tick s.input src) =
        tick s.input := by
      funext src
      split
      · subst src; rfl
      rfl
    simp only [ite_self] at h
    change Joint.Act d s.input (fun _ => .idle)
      (fun src => if src = 0 then tick s.input 0 else tick s.input src) at h
    rw [same] at h
    exact h

theorem row (same : Joint.Synced s.input) (edge : Act d p s a t) (r : Fin n) :
    Peer.Act (d.column 0) r (p r) (pair s r) (localOp r a) (pair t r) := by
  cases edge with
  | senders move load =>
    exact .upstream ((Joint.split same move).2 0) (load r)
  | @receive j k pos available =>
    by_cases eq : r = j
    · subst j
      simp only [pair,localOp,reply,tick,Completion.bind_same,↓reduceIte]
      exact .receive pos available
    simp only [pair,localOp,reply,tick,eq,↓reduceIte]
    simp only [Completion.bind,eq,↓reduceIte]
    exact .upstream .idle trivial

theorem project (run : Prefix d p s fs) :
    Joint.Prefix d s.input (fs.map toJoint) ∧
    ∀ r, Peer.Prefix (d.column 0) r (p r) (pair s r) (fs.map (toPair r)) := by
  induction run with
  | initial => exact ⟨.initial,fun _ => .initial⟩
  | append _ edge ih =>
    refine ⟨?_,fun r => ?_⟩
    · rw [List.map_append]; exact ih.1.append (forward edge)
    rw [List.map_append]
    exact (ih.2 r).append (row (Joint.project ih.1).1 edge r)

theorem aligned (fs : List (Record n)) (r : Fin n) :
    (fs.map (toPair r)).map Peer.inputFrame = (fs.map toJoint).map (Joint.takeColumn 0) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro x _
  cases h : x.action with
  | senders => simp [toPair,toJoint,pair,localOp,joint,h,Peer.inputFrame,Joint.takeColumn]
  | receive j k =>
    by_cases eq : r = j <;>
      simp [toPair,toJoint,pair,localOp,joint,h,Peer.inputFrame,Joint.takeColumn,eq]

theorem safety (valid : Valid d p) (run : Prefix d p s fs) :
    (∀ src, (port (d.column src) (s.input src)).Safe d.cap ∧ (s.input src).now = fs.length) ∧
    ∀ r, let lane := (s.input 0).lane r
      let out := s.output r
      N9.Batching.Sound (p r) out ∧ lane.nvlHead ≤ out.head ∧ out.head ≤ out.done ∧
      out.done ≤ out.tail ∧ out.tail = lane.nvlPublished ∧ out.tail ≤ lane.nvlTail ∧
      lane.nvlTail ≤ Nvl.rows (d.lane r) ∧
      (lane.retiredBit = true → out.tail = Nvl.rows (d.lane r) ∧
        ∀ src, (port (d.column src) (s.input src)).report r = d.total src) := by
  obtain ⟨both,peers⟩ := project run
  obtain ⟨cols,rows⟩ := Joint.safety valid.1 both
  refine ⟨by simpa using cols,?_⟩
  intro r lane out
  obtain ⟨ok,lower,head,_,tail⟩ := Peer.safe (valid.2 r) (peers r)
  obtain ⟨_,sent,limit,done⟩ := rows r
  exact ⟨ok,lower,head,ok.observed,tail,Nat.le_trans (Nat.le_of_eq tail) sent,limit,fun h =>
    ⟨tail.trans (done h).1,(done h).2⟩⟩

theorem grant (valid : Valid d p) (run : Prefix d p s fs) (edge : Act d p s a t)
    {src : Source} {r : Fin n} {i slot : Nat}
    (copy : localOp r a = .upstream (.reader r (.copyToNvl src i slot))) :
    let lane := (s.input 0).lane r
    slot = lane.nvlTail % 4 ∧
    lane.nvlTail = Nvl.count (d.lane r) 0 lane + Nvl.count (d.lane r) 1 lane ∧
    RingProtocol.Grant 4 lane.nvlTail lane.nvlHead
      (Peer.Released r (p r) (fs.map (toPair r)) lane.nvlHead) := by
  obtain ⟨both,peers⟩ := project run
  have step := row (Joint.project both).1 edge r
  rw [copy] at step
  exact Peer.grant (valid.2 r) (peers r) step

#assert_proof_axioms project
#assert_proof_axioms aligned
#assert_proof_axioms safety
#assert_proof_axioms grant
end ForwardCredit.Pipeline
