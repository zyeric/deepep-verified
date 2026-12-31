import NWCells
import NWEvents

/-! Visible compares the entire relation, including absence and timing.
It inspects only the masked B program, never the stream or a specification.
In particular an early snapshot is compared to a write, not an inactive read. -/
namespace Q1.Progress.Output.Dispatch.Late.Night
open CommVerify.DeepEP.Normal (F Q)
open CommVerify.EventGraph (Consistent Execution)
open Entrance PrefixData
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting Event endedRow fetch)
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

variable {B : Launch} {v : Pair.Trace B} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {n k : Nat}
    {h : Provider v n} {stop : v.Finished n} (z : Supplied u fit h stop)
    {p : Posting v} {X : Execution (Event p) Nat}
    {d : D} {r : R} {s : S} {t j value : Nat} {f : F}

def Visible (k : Nat) (d : D) (r : R) (s : S) (t j : Nat) (f : F) (value : Nat) :=
  let b := (channels u h stop fit d).plan
  let cap := ((z.placed.view (rings u h stop fit)).port d).capture
  let P := _root_.W2.Mask.program z.source.g.p (W2.Full.prefixAt z k)
  ∃ i : b.Event r, b.key i = (s,t) ∧ b.row i = j ∧
    P.access (cap.ev i.1 r (.emit i.2 f)) = .write ∧
    P.writeValue (cap.ev i.1 r (.emit i.2 f)) = value

theorem visible (family : W2.Full.AllCuts z)
    (ok : Consistent (_root_.W2.Stream.prefixAt u.bytes h.cold p k) X) :
    Cell X k d r s t j f value ↔ Visible z k d r s t j f value := by
  constructor
  · intro hit
    obtain ⟨⟨item,a,key,row⟩,spec⟩ := (meaning ok).mp hit
    obtain ⟨w,l⟩ := line h.cold a
    let x : Direct.Row v d k := ⟨r,item,a⟩
    have seen := retainedLine h.cold (n := k) (w := v) ⟨rfl,fun _ _ => rfl⟩ stop x l
    let y : Direct.Row v d n := ⟨r,item,seen.observed⟩
    obtain ⟨i,w',b,ev,_⟩ := entry z y
    have e : w = w' := seen.unique ev.path.batch.line
    subst w'
    obtain ⟨_,_,_,matchKey,matchRow⟩ := ev.mirror.fields.matched
    have a0 := (W2.Full.atFinish family ok y ev.path.batch.line l.ended (.x 0) 0 f).2.2
    have val : (u.bytes d).value y f = value := by
      change Q.spec ((u.bytes d).input r) (item.key B).1 (item.key B).2 f = value
      rw [key]
      exact spec
    have writer := (ev.readback f).1
    refine ⟨i,matchKey.symm.trans key,matchRow.symm.trans row,?_,?_⟩
    · rw [writer] at a0
      exact a0.1
    rw [writer] at a0
    exact a0.2.1.trans (a0.2.2.trans val)
  rintro ⟨i,matchKey,matchRow,wr,eq⟩
  obtain ⟨item,a,w,b,ev,_⟩ := byEvent z d r i
  let y : Direct.Row v d n := ⟨r,item,a⟩
  have key := ev.mirror.fields.matched.2.2.2.1.trans matchKey
  have row := ev.mirror.fields.matched.2.2.2.2.trans matchRow
  have early := ((restricted z y family ev k).2 f).1.mp (_root_.W2.Mask.wr.mp wr).1
  have active := (W2.Full.atFinish family ok y ev.path.batch.line early (.x 0) 0 f).2.2.2.1
  rw [(ev.readback f).1] at active
  exact ⟨endedRow y ev.path.batch.line,early,rfl,rfl,key,
    Prod.ext rfl (Prod.ext rfl row),active.symm.trans eq⟩

theorem lookup (ok : Consistent (_root_.W2.Stream.prefixAt u.bytes h.cold p k) X)
    (done : v.Finished k) :
    (∃ j, Cell X k d r s t j f value) ↔ Lookup.answer z.observers d r s t f = some value := by
  rw [publicCell ok done,z.checked.2.1.read]
  exact and_congr_right fun _ => eq_comm

theorem maskedAnswer (family : W2.Full.AllCuts z) (done : v.Finished k) :
    (∃ j, Visible z k d r s t j f value) ↔ Lookup.answer z.observers d r s t f = some value := by
  have ok := (logical u h.cold (Posting.now v)).2.1 k
  exact (exists_congr fun _ => (visible z family ok).symm).trans (lookup z ok done)

#assert_proof_axioms visible
#assert_proof_axioms lookup
#assert_proof_axioms maskedAnswer
#print axioms visible
end Q1.Progress.Output.Dispatch.Late.Night
