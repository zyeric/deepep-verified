import ChainTmaPipe
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Q.Tma
open CommVerify.Completion
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

variable {q : Q}

-- Receiver: each component is a byte in the 1536-byte X transfer.
-- Multiple byte operations of one word map to one uniform-sized event.
inductive Access
  | load | fill | pull | emit

def Access.part (b : Fin 1536) : Access → Part 1536
  | .load => .fetch b | .fill => .fill b | .pull => .pull b | .emit => .store b

def word (b : Fin 1536) : XWord := ⟨b.val/4,by omega⟩
def firstByte (w : XWord) : Fin 1536 := ⟨4*w.val,by omega⟩
theorem aligned (w : XWord) : word (firstByte w) = w := Fin.ext (by simp [word,firstByte])

def event (j : q.I) (w : XWord) : Access → Ev q
  | .load => .load j (.x w) | .fill => .fill j w | .pull => .pull j w
  | .emit => .emit j (.x w)

-- Structure-preserving embedding of the selected async operations into
-- the joint execution. The normalized arena is one queue's suballocation.
-- Global source visibility and the later stream handoff remain external.
def RxMap (R : Rel 1536) (e : q.Ex) :=
  ∀ i j : q.I, ∀ a b : Access, ∀ u v,
    R i.val (a.part u) j.val (b.part v) →
      e.cause (event i (word u) a) (event j (word v) b)

def inputBase (q : Q) (j : q.I) := 1584*(j.val%q.capacity)
def outputBase (q : Q) (j : q.I) := 1536*q.row j

def Receiver (e : q.Ex) :=
  ∃ (r : Trace q 1536) (R : Rel 1536), Pipe r R ∧ RxMap R e ∧
    ∀ j, (r.incoming j).source = inputBase q j ∧
      (r.incoming j).destination = 0 ∧ (r.outgoing j).copy.destination = outputBase q j

namespace Receiver
variable {e : q.Ex} (rx : Receiver e)
include rx

theorem land (j : q.I) (w : XWord) : e.cause (.load j (.x w)) (.fill j w) := by
  obtain ⟨_,_,p,f,_⟩ := rx
  have := f j j .load .fill _ _ (p.land j (firstByte w))
  rwa [aligned] at this

theorem ready (j : q.I) (w : XWord) : e.cause (.fill j w) (.pull j w) := by
  obtain ⟨_,_,p,f,_⟩ := rx
  have := f j j .fill .pull _ _ (p.ready j (firstByte w) (firstByte w))
  rwa [aligned] at this

theorem copy (j : q.I) (w : XWord) : e.cause (.pull j w) (.emit j (.x w)) := by
  obtain ⟨_,_,p,f,_⟩ := rx
  have := f j j .pull .emit _ _ (p.copy j (firstByte w))
  rwa [aligned] at this

theorem retireNext (i j : q.I) (w : XWord) (eq : i.val+1=j.val) :
    e.cause (.pull i w) (.fill j w) := by
  obtain ⟨_,_,p,f,_⟩ := rx
  have := f i j .pull .fill _ _ (p.retireNext i j (firstByte w) (firstByte w) eq)
  rwa [aligned] at this

omit rx in
theorem witnessFor {h : q.Valid} (t : Plan h) (d : Input) (v : Values q) (early : Nat → Bool) :
    Receiver (t.serial d v) := by
  refine ⟨_,_,schedule early (inputBase q) (outputBase q) 0 (by decide : 0<1536)
    (by decide) (by decide),?_,fun j => ⟨rfl,rfl,rfl⟩⟩
  intro i j a b u z rel
  have le : i.val ≤ j.val := by unfold order at rel;omega
  have ord := h.nondecreasing le
  change t.lt _ _
  cases a <;> cases b <;>
    simp only [order,Access.part,rank,Plan.lt,Plan.clock,event] at rel ⊢ <;> omega

omit rx in
theorem witness {h : q.Valid} (t : Plan h) (d : Input) (v : Values q) :
    Receiver (t.serial d v) := witnessFor t d v (fun _ => false)
end Receiver

-- Forwarder: the last source byte can vary from one hit to the next.
-- A service clock here is a logical ordering witness, not an SM clock.
-- A single hit ordinal spans all input domains and all scans of this warp.
-- Only hits issue the 1584-byte transfer; padding is serviced too.
inductive Mark
  | src (b : Fin 1584)
  | full
def Mark.part : Mark → Part 1584
  | .src b => .fetch b
  | .full => .full

def time (service : q.I → Fin 1584 → Nat) (complete : q.I → Nat) (j : q.I) : Mark → Nat
  | .src b => service j b
  | .full => complete j

structure TxMap (q : Q) (R : Rel 1584) (service : q.I → Fin 1584 → Nat)
    (read complete reported : q.I → Nat) : Prop where
  max : ∀ j, (∀ b, service j b ≤ read j) ∧ ∃ b, service j b = read j
  embed : ∀ i j : q.I, ∀ a b : Mark, R i.val a.part j.val b.part →
    time service complete i a < time service complete j b
  -- Projection to the release report of the scan containing this hit.
  report : ∀ j : q.I, R j.val .full j.val .join → complete j < reported j

def Forward (q : Q) (read complete reported : q.I → Nat) :=
  ∃ (r : Trace q 1584) (R : Rel 1584) (service : q.I → Fin 1584 → Nat),
    Pipe r R ∧ TxMap q R service read complete reported ∧
    ∀ j, (r.incoming j).destination = 0 ∧ (r.outgoing j).copy.destination = inputBase q j

-- Distinct global and warp-shared address spaces. "src" is the RDMA
-- displacement in the two-channel arena, while global destinations are
-- relative to this NVL queue (see nvlBytes in ChainTmaBind).
def ForwardAt (q : Q) (src read complete reported : q.I → Nat) :=
  ∃ (r : Trace q 1584) (R : Rel 1584) (service : q.I → Fin 1584 → Nat),
    Pipe r R ∧ TxMap q R service read complete reported ∧
    ∀ j, (r.incoming j).source = src j ∧ (r.incoming j).destination = 0 ∧
      (r.outgoing j).copy.destination = inputBase q j

namespace ForwardAt
variable {q : Q} {src read complete reported : q.I → Nat}
theorem forward (f : ForwardAt q src read complete reported) :
    Forward q read complete reported := by
  obtain ⟨r,R,service,pipe,tx,pos⟩ := f
  exact ⟨r,R,service,pipe,tx,fun j => (pos j).2⟩

end ForwardAt

namespace Forward
variable {read complete reported : q.I → Nat} (f : Forward q read complete reported)
include f
theorem beforeFull (j : q.I) : read j < complete j := by
  obtain ⟨_,_,_,p,tx,_⟩ := f
  obtain ⟨b,eq⟩ := (tx.max j).2
  rw [← eq]
  exact tx.embed j j (.src b) .full (p.through j b)

theorem finish (j : q.I) : complete j < reported j := by
  obtain ⟨_,_,_,p,tx,_⟩ := f
  exact tx.report j (p.finish j)

theorem before (j : q.I) : read j < reported j := Nat.lt_trans (f.beforeFull j) (f.finish j)

theorem later (i j : q.I) (eq : i.val+1=j.val) : complete i < read j := by
  obtain ⟨_,_,_,p,tx,_⟩ := f
  obtain ⟨b,last⟩ := (tx.max j).2
  rw [← last]
  exact tx.embed i j .full (.src b)
    (p.trans (p.finish i) (p.trans (p.reissue _ _ eq) (p.started j b)))

omit f in
private theorem gap (a : ∀ j, read j < complete j)
    (next : ∀ i j : q.I, i.val+1=j.val → complete i < read j)
    (i j : q.I) (lt : i.val<j.val) : complete i < read j := by
  obtain ⟨k,hk⟩ := j
  induction k with
  | zero => simp at lt
  | succ k ih =>
    change i.val<k+1 at lt
    by_cases same : i.val=k
    · exact next i _ (by simp [same])
    let m : q.I := ⟨k,by omega⟩
    exact Nat.lt_trans (ih m.isLt (by simp;omega)) (Nat.lt_trans (a m) (next m _ rfl))

omit f in
theorem timed (q : Q) (read complete reported : q.I → Nat) (a : ∀ j, read j < complete j)
    (b : ∀ j, complete j < reported j) (next : ∀ i j : q.I, i.val+1=j.val → complete i < read j)
    (early : Nat → Bool) (src : q.I → Nat) :
    ∃ (r : Trace q 1584) (R : Rel 1584),
      Pipe r R ∧ TxMap q R (fun j _ => read j) read complete reported ∧
      ∀ j, (r.incoming j).source = src j ∧ (r.incoming j).destination = 0 ∧
        (r.outgoing j).copy.destination = inputBase q j := by
  refine ⟨_,_,
    schedule early src (inputBase q) 0 (by decide : 0<1584) (by decide) (by decide),
    ⟨fun j => ⟨fun _ => Nat.le_refl _,0,rfl⟩,?_,fun j _ => b j⟩,fun _ => ⟨rfl,rfl,rfl⟩⟩
  intro i j x y rel
  have ai := a i
  have aj := a j
  rcases rel with lt|⟨eq,lt⟩
  · have g := gap a next i j lt
    cases x <;> cases y <;> simp only [time] <;> omega
  · obtain rfl := Fin.ext eq
    cases x <;> cases y <;> simp only [rank,Mark.part,time] at lt ⊢ <;> omega

omit f in
theorem witnessAt (q : Q) (read complete reported : q.I → Nat) (a : ∀ j, read j < complete j)
    (b : ∀ j, complete j < reported j) (next : ∀ i j : q.I, i.val+1=j.val → complete i < read j)
    (early : Nat → Bool) (src : q.I → Nat) : ForwardAt q src read complete reported := by
  obtain ⟨r,R,h⟩ := timed q read complete reported a b next early src
  exact ⟨r,R,_,h⟩

omit f in
theorem witnessFor (q : Q) (read complete reported : q.I → Nat) (a : ∀ j, read j < complete j)
    (b : ∀ j, complete j < reported j) (next : ∀ i j : q.I, i.val+1=j.val → complete i < read j)
    (early : Nat → Bool) (src : q.I → Nat) : Forward q read complete reported :=
  (witnessAt q read complete reported a b next early src).forward

omit f in
theorem witness (q : Q) (read complete reported : q.I → Nat) (a : ∀ j, read j < complete j)
    (b : ∀ j, complete j < reported j) (next : ∀ i j : q.I, i.val+1=j.val → complete i < read j) :
    Forward q read complete reported := witnessFor q read complete reported a b next
      (fun _ => false) (fun j => j.val*1584)
end Forward

#assert_proof_axioms Receiver.witnessFor
#assert_proof_axioms Receiver.retireNext
#assert_proof_axioms Receiver.ready
#assert_proof_axioms Receiver.land
#assert_proof_axioms Receiver.copy
#assert_proof_axioms Forward.before
#assert_proof_axioms Forward.later
#assert_proof_axioms Forward.witnessFor

end CommVerify.DeepEP.Normal.Q.Tma
