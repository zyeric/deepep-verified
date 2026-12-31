import AMNecessaryOne

/-! Every mapped access lies in one of four timing classes. Record
the actual device cut gate as a separate coordinate. In particular
neither the host sample nor the peer-store gate is silently retimed. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F Use)
open _root_.W2.Stream (Event Posting Issue active)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n} {z : Supplied u fit h done} {s : Source v n u}
    {p : Posting v} {i : Event p} {e : z.source.g.E}

def BeforePut (s : Source v n u) (a : Visit v d n) (e : s.g.E) :=
  ∃ f, e = s.read d a.row f ∨ s.g.x.cause e (s.read d a.row f)

def AfterLoad (s : Source v n u) (a : Visit v d n) (e : s.g.E) :=
  ∃ f, e = (s.m d).read a.row (.rdma f) ∨ s.g.x.cause ((s.m d).read a.row (.rdma f)) e

inductive Phase (s : Source v n u) (a : Visit v d n) (t : Issue v → Nat) (e : s.g.E) :
    Nat → Nat → Prop
  | landing (f : F) (atLand : e = (s.m d).writer a.row (.rdma f)) : Phase s a t e a.clock.pack a.clock.land
  | copy (early : BeforePut s a e) (late : AfterLoad s a e) : Phase s a t e a.clock.copy a.clock.copy
  | posting (use : Use) (atSlot : e = (s.m d).writer a.row (.slot use)) :
      Phase s a t e (t a.issue) a.clock.copy
  | result (r) (late : a.clock.finish ≤ r) : Phase s a t e a.clock.finish r

theorem fillBefore (s : Source v n u) (a : Visit v d n) (f : F) :
    BeforePut s a (s.write d a.row f) := by
  have flight := (s.provider d).flight
  exact ⟨f,.inr (s.g.ok.causeTrans ((flight.arrived a.row f).cause s.g.ok)
    (s.g.ok.causeTrans ((flight.issued a.row).cause s.g.ok) ((flight.reads a.row f).cause s.g.ok)))⟩

variable (t : Issue v → Nat)
local notation "alt" => raw u.bytes h.cold p t
local notation "live" => W2.Full.prefixAt z

def FetchTime (_z : Supplied u fit h done) (a : Port v n) :=
  match a.layer with
  | .data (.output _) => n-1
  | _ => a.readTick

theorem fetchGate (fixed0 : OnGraph z) (p : Posting v) (a : Port v n) (k : Nat) :
    live k (a.read z.source) ↔ FetchTime z a < k := by
  have law := a.gates z p Issue.start fixed0.base.endpoint fixed0.host k
  rw [law.sample,law.readAt]
  rcases a with ⟨d,a,layer⟩
  cases layer with
  | work f => exact ⟨And.left,fun h0 => ⟨h0,by intro _ eq; cases eq⟩⟩
  | data stage =>
    cases stage with
    | rdma f | slot f | tile f => exact ⟨And.left,fun h0 => ⟨h0,by intro _ eq; cases eq⟩⟩
    | output f =>
      have last := a.line.ended
      constructor
      · rintro ⟨_,ready⟩
        have enough := ready f rfl
        change n-1 < k
        omega
      intro after
      change n-1 < k at after
      exact ⟨show a.clock.finish < k by omega,fun _ _ => by omega⟩

theorem readPhase (z : Supplied u fit h done) (a : Port v n) :
    Phase z.source a.visit t (a.read z.source) a.readTick (FetchTime z a) := by
  rcases a with ⟨d,a,layer⟩
  cases layer with
  | work f => exact .copy ⟨f,.inl rfl⟩ ⟨f,.inr (bufferFence a z.source f f)⟩
  | data stage =>
    cases stage with
    | rdma f => exact .copy ⟨f,.inr (bufferFence a z.source f f)⟩ ⟨f,.inl rfl⟩
    | slot _ | tile _ => exact .result _ (Nat.le_refl _)
    | output _ =>
      have last := a.line.ended
      exact .result (n-1) (show a.clock.finish ≤ n-1 by omega)

theorem writePhase (z : Supplied u fit h done) (a : Port v n) :
    Phase z.source a.visit t (a.write z.source) (a.writeTick t) a.storeTick := by
  rcases a with ⟨d,a,layer⟩
  cases layer with
  | work f =>
    exact .copy (fillBefore z.source a f)
      ⟨f,.inr (((z.source.provider d).flight.inbound a.row f).cause z.source.g.ok)⟩
  | data stage =>
    cases stage with
    | rdma f => exact .landing f rfl
    | slot op => exact .posting op rfl
    | tile _ | output _ => exact .result _ (Nat.le_refl _)

theorem matchedPhase (fixed0 : OnGraph z) (a : Image p z.source i e) :
    ∃ d, ∃ x : Visit v d n, ∃ r, (∀ k, live k e ↔ r < k) ∧
      Phase z.source x t e (stamp alt i) r := by
  have alive : active alt i := (((fixed0.images p).domain i).mp ⟨e,a⟩).1
  have identify {x y : Nat} (eq : ∀ k, x < k ↔ y < k) : x = y :=
    Nat.le_antisymm (Nat.le_of_lt_succ ((eq _).mpr (Nat.lt_succ_self _)))
      (Nat.le_of_lt_succ ((eq _).mp (Nat.lt_succ_self _)))
  cases a with
  | rd a =>
    have time : stamp alt (a.rd p) = a.readTick :=
      identify fun k => (inside alive).symm.trans
        (a.gates z p t fixed0.base.endpoint fixed0.host k).readAt
    rw [time]
    exact ⟨_,a.visit,_,fetchGate fixed0 p a,readPhase t z a⟩
  | wr a =>
    have time : stamp alt (a.wr p) = a.writeTick t :=
      identify fun k => (inside alive).symm.trans
        (a.gates z p t fixed0.base.endpoint fixed0.host k).writeAt
    rw [time]
    exact ⟨_,a.visit,_,fun k => (a.gates z p t fixed0.base.endpoint fixed0.host k).device,
      writePhase t z a⟩

#assert_proof_axioms fetchGate
#assert_proof_axioms readPhase
#assert_proof_axioms writePhase
#assert_proof_axioms matchedPhase
#print axioms matchedPhase
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
