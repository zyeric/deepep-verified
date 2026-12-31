import AMLandingDemand
import AMGapBuffer

/-! Classify both endpoints of every first gap on a cold trace.
Reusing a peer slot consumes its original issue. Every tile and
output store already belongs to an ended line. Only landing and
the private staging buffer can contribute choices. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
open CommVerify.DeepEP.Normal (F)
open EveningC.SerialCut (prior)
open _root_.W2.Open.Landing (Ever)
open _root_.W2.Stream (Event Posting Issue Ended fill deposit peers stage fetch)
set_option maxRecDepth 65536
set_option maxHeartbeats 23000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {x y : Event p}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

theorem peerPaid (a : p.Written) (f : F) (wr : (sch).access y = .write)
    (loc : (sch).addr (deposit p a f) = (sch).addr y)
    (before : prior sch (deposit p a f) y) :
    ∃ e : Ended v, p.done e = a := by
  rcases y with b|d|m|t|out
  · cases loc
  · cases loc
  · rcases m with ⟨b,g⟩|r
    · have eq : (a.val.owner,a.val.j%4,f) = (b.val.owner,b.val.j%4,g) :=
        Sum.inl.inj (Sum.inr.inj (Sum.inr.inj loc))
      have index : a.val.j < b.val.j :=
        (bankWW (peers u.bytes cold p) (a,f) (b,g) eq).mp before
      obtain ⟨same,rest⟩ := Prod.mk.inj eq
      obtain ⟨e,paid,_⟩ := a.val.recycle cold b.val same index (Prod.mk.inj rest).1
      exact ⟨e,Subtype.ext paid⟩
    cases wr
  · cases loc
  cases loc

theorem peerNoGap (a : p.Written) (f : F) :
    ¬ FirstGap sch (Used p) (deposit p a f) y := by
  intro h
  obtain ⟨e,eq⟩ := peerPaid u cold p a f h.pair.last h.pair.same h.pair.time
  have used := peerSupplies u cold p e f
  rw [eq] at used
  exact ((traceGap_iff u cold p).mp h).2.2.2 used

inductive GapAt (p : Posting v) : Event p → Event p → Prop
  | landing (d c : D) (s : S) (q : Nat) (f : F)
      (initial : q < 4) (reused : Ever v d c s (q+4)) (missing : ¬ Delivered v d c s q) :
      GapAt p (reservedWord p d c s q f) (reservedWord p d c s (q+4) f)
  | buffer (i j : Issue v) (f : F)
      (same : i.owner = j.owner) (zero : i.j = 0) (one : j.j = 1) (missing : ¬ Deps.Served i) :
      GapAt p (fill p i f) (fill p j f)

theorem gapAt_iff : FirstGap sch (Used p) x y ↔ GapAt p x y := by
  constructor
  · intro h
    have wr := h.pair.first
    have miss := ((traceGap_iff u cold p).mp h).2.2.2
    rcases x with ⟨d,op⟩ | (⟨i,f⟩|r) | (⟨a,f⟩|r) | (⟨e,w⟩|r) | (⟨e,f⟩|r)
    · obtain ⟨c,s,q,g,rfl⟩ := landingOp u cold p d op wr
      obtain ⟨k,_,_,rfl⟩ :=
        landingWriter u cold p (d := d) (c := c) (s := s) (q := q) (f := g)
          h.pair.last h.pair.same
      obtain ⟨initial,step,paid,empty⟩ := (landingGap_iff u cold p d c s q k g).mp h
      subst k
      exact .landing d c s q g initial paid empty
    · obtain ⟨j,own,rfl⟩ := bufferWriter u cold p (i := i) (f := f) h.pair.last h.pair.same
      obtain ⟨zero,one,none⟩ := (bufferGap_iff u cold p own f).mp h
      exact .buffer i j f own zero one none
    · cases wr
    · exact (peerNoGap u cold p a f h).elim
    · cases wr
    · exact (miss ⟨stage p e w,.tile e w,rfl⟩).elim
    · cases wr
    · exact (miss ⟨fetch p e f,.result e f,rfl⟩).elim
    cases wr
  intro cell
  cases cell with
  | landing d c s q g initial paid empty =>
    exact (landingGap_iff u cold p d c s q (q+4) g).mpr ⟨initial,rfl,paid,empty⟩
  | buffer i j g same zero one none =>
    exact (bufferGap_iff u cold p same g).mpr ⟨zero,one,none⟩

#assert_proof_axioms peerPaid
#assert_proof_axioms peerNoGap
#assert_proof_axioms gapAt_iff
#print axioms peerNoGap
#print axioms gapAt_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
