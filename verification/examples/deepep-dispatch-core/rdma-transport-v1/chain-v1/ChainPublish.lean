import ChainTime
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Chain
open CommVerify.EventGraph

open Q.Tma
def first : F → ByteIx
  | .x w => ⟨4*w.val,by omega⟩
  | .domain => 1536
  | .mask => 1540
  | .idx k => ⟨1544+4*k.val,by omega⟩
  | .weight k => ⟨1560+4*k.val,by omega⟩

variable {q : Q} {t : Trace q 1584} {R : Rel 1584}

theorem throughLast (pipe : Pipe t R) (i j : q.I) (le : i.val ≤ j.val) (b : ByteIx) :
    R i.val (.store b) j.val .join := by
  obtain ⟨k,hk⟩ := j
  induction k with
  | zero =>
    obtain rfl := Fin.ext (show i.val=(⟨0,hk⟩ : q.I).val by simp at le ⊢;omega)
    exact pipe.trans (pipe.drained _ _) (pipe.finish _)
  | succ k ih =>
    by_cases eq : i.val=k+1
    · obtain rfl := Fin.ext (show i.val=(⟨k+1,hk⟩ : q.I).val from eq)
      exact pipe.trans (pipe.drained _ _) (pipe.finish _)
    let m : q.I := ⟨k,by omega⟩
    let j : q.I := ⟨k+1,hk⟩
    have prev := ih m.isLt (by simp at le ⊢;omega)
    exact pipe.trans prev (pipe.trans (pipe.reissue m j rfl)
      (pipe.trans (pipe.started j b) (pipe.trans (pipe.through j b) (pipe.finish j))))

namespace Channel.Clock
variable {a : Channel} (c : a.Clock) (ch : D) (r : Reader)

-- One publication cut per nonempty scan. Embed a word in the cut only
-- once all its bytes precede the join of that scan's last transaction.
def Handoff (e : (a.queue r).Ex) :=
  ∃ (t : Trace (a.queue r) 1584) (R : Rel 1584),
    Pipe t R ∧ TxMap (a.queue r) R (c.atHit r) (c.last r) (c.done r) (a.paid r) ∧
    (∀ j, (t.incoming j).source = (a.path r).source a.p r ch a.capacity j ∧
      (t.incoming j).destination = 0 ∧
      (t.outgoing j).copy.destination = inputBase (a.queue r) j) ∧
    ∀ k j, (a.queue r).contains k j → j.val+1=(a.queue r).top k →
      ∀ i f, (a.queue r).contains k i →
      (∀ b : ByteIx, (first f).val ≤ b.val → b.val < (first f).val+4 →
        R i.val (.store b) j.val .join) → e.cause (.put i f) (.post k)

theorem publish (timed : c.Timed ch r) (h : (a.queue r).Valid) (e : (a.queue r).Ex) :
    c.Handoff ch r e ↔
      ∀ k i f, (a.queue r).contains k i → e.cause (.put i f) (.post k) := by
  constructor
  · rintro ⟨_,_,pipe,_,_,map⟩ k i f mem
    obtain ⟨lo,hi⟩ := mem
    have := h.finite k
    let j : (a.queue r).I := ⟨(a.queue r).top k-1,by omega⟩
    apply map k j ⟨by simp [j];omega,by simp [j];omega⟩ (by simp [j];omega) i f ⟨lo,hi⟩
    exact fun b _ _ => throughLast pipe i j (by simp [j];omega) b
  · intro issued
    obtain ⟨t,R,pipe,tx,pos⟩ := timed
    exact ⟨t,R,pipe,tx,pos,fun k _ _ _ i f mem _ => issued k i f mem⟩

#assert_proof_axioms publish
end Channel.Clock
end CommVerify.DeepEP.Normal.Chain
