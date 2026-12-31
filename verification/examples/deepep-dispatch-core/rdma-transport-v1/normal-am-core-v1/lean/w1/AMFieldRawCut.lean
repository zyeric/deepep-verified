import AMFieldCalendar
import AMFieldExact

/-! Independent cut executions need not extend to the full program.
For a retimed cut, paths generated inside that cut suffice. Under ByRead,
all original flow edges point forward at whole-tick granularity. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Consistent Execution)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting Issue active byCut)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
local notation "maskP" => _root_.W2.Mask.program

section
variable {E A : Type} {s : EveningC.SerialCut.Schedule E A} {L : E → Prop}
    {S : E → E → Prop} {Y : Execution E Nat}

theorem closedReads (span : _root_.W2.Open.Intervals s)
    (ok : Consistent (ordered (maskP (program s) L) S) Y)
    (cover : Covers (maskP (program s) L) Y.cause)
    (past : ∀ i j, localOrder (program s) i j → L j → L i) :
    FixedReads (ordered (maskP (program s) L) S) s Y := by
  intro r rd
  obtain ⟨on0,read⟩ := _root_.W2.Mask.rd.mp rd
  have h := span.spans r read
  have loc : localOrder (program s) (s.fromWrite r) r :=
    ⟨h.supply,h.alias,.inl ⟨h.writer,.inl read⟩⟩
  have src := past _ _ loc on0
  have aux := restore_cause ((Clocked.serial s).mask L) cover ok
  have first := aux.programOrderCausal (a := s.fromWrite r) (b := r) ⟨src,on0,h.supply⟩
  have wr := (_root_.W2.Mask.wr (P := program s)).mpr ⟨src,h.writer⟩
  have same : Y.readsFrom r = s.fromWrite r := by
    apply aux.readsFromUnique rd first
    intro z write eq
    obtain ⟨inside0,actual⟩ := _root_.W2.Mask.wr.mp write
    rcases h.separated z actual eq with hit|before|after
    · exact .inl hit
    · exact .inr (.inl (aux.causalWritesCoherent write wr (eq.trans h.alias.symm)
        (aux.programOrderCausal ⟨inside0,src,before⟩)))
    exact .inr (.inr (aux.programOrderCausal ⟨on0,inside0,after⟩))
  have masked : localOrder (maskP (program s) L) (s.fromWrite r) r := by
    rw [← local_mask]
    exact ⟨src,on0,loc⟩
  have value := ok.valueAgreement rd
  rw [same] at value
  exact EveningC.readOf ok rd (cover _ _ masked) same value
end

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v) (tick : Issue v → Nat)
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {k : Nat} {i j : Event p}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "alt" => raw u.bytes cold p tick
local notation "window0" => byCut alt k

theorem rawClosed (h : ByRead p tick) (n : Nat) : Deps.Closed u cold p (byCut alt n) := by
  intro a b edge top
  have on0 : active alt a :=
    edge.elim (fun loc => left_active (s := sch) loc) (fun d => (depActive u cold p d).1)
  have le : stamp alt a ≤ stamp alt b := by
    rcases edge with loc|d
    · have bound := rawCoarse u.bytes cold p tick h a b loc.2.1 loc.1
      unfold stamp
      omega
    exact coarseLinks u.bytes cold p tick h a b (.inr d)
  exact (inside on0).mpr (Nat.lt_of_le_of_lt le ((inside top.1).mp top))

def CutBuilds (S : Event p → Event p → Prop) (n : Nat) :=
  ∀ a b, steps u cold p a b → byCut alt n b → Chain (restricted S (byCut alt n)) a b

theorem directBuilds (h : ByRead p tick) (keep : ∀ a b, steps u cold p a b → R a b) (n : Nat) :
    CutBuilds u cold p tick R n :=
  fun a b e top => .edge ⟨rawClosed u cold p tick h n a b (inFlow u cold p a b e) top,
    top,keep a b e⟩

theorem cutBuilds (h : ByRead p tick) (g : Builds u cold p R)
    (sub : ∀ a b, R a b → flow u cold p a b) (n : Nat) : CutBuilds u cold p tick R n := by
  intro a b edge top
  exact (Deps.keepPath (T := R) (R := R) (live := byCut alt n)
    (fun x y d on0 => ⟨rawClosed u cold p tick h n x y (sub x y d) on0,d⟩)
    (g a b edge) top).2

theorem cutCarry (h : ByRead p tick) (g : CutBuilds u cold p tick R k)
    (ok : Consistent (maskP (ordered (program sch) R) window0) X)
    (path : Chain (steps u cold p) i j) (top : window0 j) : X.cause i j := by
  have within := Deps.keepPath (T := steps u cold p) (R := steps u cold p) (live := window0)
    (fun x y d on0 => ⟨rawClosed u cold p tick h k x y (inFlow u cold p x y d) on0,d⟩)
    path top
  have part := within.2
  clear within path top
  induction part with
  | edge d => exact (g _ _ d.2.2 d.2.1).causal (P := maskP (program sch) window0) ok
  | join _ _ left right => exact ok.causeTrans left right

theorem cutFixed (h : ByRead p tick) (g : CutBuilds u cold p tick R k)
    (ok : Consistent (maskP (ordered (program sch) R) window0) X) :
    FixedReads (maskP (ordered (program sch) R) window0) alt X := by
  have cov : Covers (maskP (program sch) window0) X.cause := by
    intro a b edge
    rw [← local_mask] at edge
    exact cutCarry u cold p tick h g ok (coverage u cold p a b edge.2.2) edge.2.1
  have reads := closedReads (_root_.W2.Stream.spans u.bytes cold p)
    (L := window0) (S := restricted R window0) ok cov
    (fun a b e => rawClosed u cold p tick h k a b (.inl e))
  exact reads

#assert_proof_axioms closedReads
#assert_proof_axioms rawClosed
#assert_proof_axioms directBuilds
#assert_proof_axioms cutBuilds
#assert_proof_axioms cutCarry
#assert_proof_axioms cutFixed
#print axioms cutFixed
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
