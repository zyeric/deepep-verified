import EVSourceOrder

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program Consistent)
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E}
    {Y : Execution (Carrier z p) Nat} {a b : Carrier z p} {i j : Event p}

namespace SourceVisit
local notation "guard0" => Join.guarded u h.cold p n
local notation "code0" => added z p guard0 H

variable {d : D}
open CommVerify.DeepEP.Normal (F Use XWord)
open EveningC (Read)
open _root_.W2.Stream (load fill pull deposit take store stage emit)

/-- The two positions denote one pair of actual endpoints. We derive their
    non-aliasing as events, both order fields and exact occurrence in cuts. -/
def Action (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (i j : Event p) (a b : Carrier z p) (t : Nat) :=
  let P := added z p (Join.guarded u h.cold p n) H
  Match z p i a ∧ Match z p j b ∧ Join.guarded u h.cold p n i j ∧
    a ≠ b ∧ P.programOrder a b ∧ Y.cause a b ∧
    ∀ k, ((_root_.W2.Mask.program P (Live z p k)).programOrder a b ↔ t < k) ∧
      ((_root_.W2.Mask.execution Y (Live z p k)).cause a b ↔ t < k)

theorem atStep (g : Join.Recorded z p H Y) {t : Nat}
    (l : Match z p i a) (r : Match z p j b) (edge : guard0 i j)
    (time : ∀ k, Live z p k b ↔ t < k) : Action z p H Y i j a b t := by
  have po : (code0).programOrder a b := .inr ⟨i,j,l,r,edge⟩
  have ca := g.actual.valid.programOrderCausal po
  have diff : a ≠ b := by
    rintro rfl
    exact g.actual.valid.causeIrrefl _ ca
  refine ⟨l,r,edge,diff,po,ca,fun k => ⟨⟨fun rel => (time k).mp rel.2.1,?_⟩,
    ⟨fun rel => (time k).mp rel.2.1,?_⟩⟩⟩
  · exact fun lt => ⟨g.past k a b ca ((time k).mpr lt),(time k).mpr lt,po⟩
  exact fun lt => ⟨g.past k a b ca ((time k).mpr lt),(time k).mpr lt,ca⟩

def Actions (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (x : Visit v d n) :=
  let N := node z p x
  let A := Action z p H Y
  let O : F → Carrier z p := fun f => .inl ((z.source.m d).writer x.row (.output f))
  (∀ f, A (probe x p).val (load p x.issue f) (.inr (probe x p)) (N (.load f)) x.clock.copy ∧
    A (load p x.issue f) (fill p x.issue f) (N (.load f)) (N (.fill f)) x.clock.copy) ∧
  (∀ t : Use, A (pull p x.issue t.field) (deposit p (p.done x.endAt) t.field)
    (N (.pull t.field)) (N (.put t)) x.clock.copy) ∧
  (∀ w : XWord, A (take p x.endAt (.x w)) (store p x.endAt w)
    (N (.slot (.x w))) (N (.store w)) x.clock.finish ∧
    A (stage p x.endAt w) (emit p x.endAt (.x w)) (N (.tile w)) (O (.x w)) x.clock.finish) ∧
  (∀ t f, EveningC.Fields.slotInput f t →
    A (take p x.endAt t) (emit p x.endAt f) (N (.slot t)) (O f) x.clock.finish)

theorem actions (fixed0 : OnGraph z) (g : Join.Recorded z p H Y) (x : Visit v d n) :
    Actions z p H Y x := by
  let mem (s : Direct.Stage) : Channel.Port v n := ⟨d,x,.data s⟩
  let work (f : F) : Channel.Port v n := ⟨d,x,.work f⟩
  have finish (f : F) (k : Nat) :
      Live z p k (.inl ((z.source.m d).writer x.row (.output f))) ↔ x.clock.finish < k :=
    ((mem (.output f)).gates z p Issue.start fixed0.base.endpoint fixed0.host k).device
  have dates := (g.visits d x).dates
  refine ⟨fun f => ⟨?_,?_⟩,fun t => ?_,fun w => ⟨?_,?_⟩,fun t f used => ?_⟩
  · exact atStep g rfl (Channel.Image.rd (mem (.rdma f))) (.inr (.copy x f)) (dates (.load f))
  · exact atStep g (Channel.Image.rd (mem (.rdma f))) (Channel.Image.wr (work f))
      (.inl (.inr (.input x.issue f))) (dates (.fill f))
  · exact atStep g (Channel.Image.rd (work t.field)) (Channel.Image.wr (mem (.slot t)))
      (.inl (.inr (.post (p.done x.endAt) t.field))) (dates (.put t))
  · exact atStep g (Channel.Image.rd (mem (.slot (.x w)))) (Channel.Image.wr (mem (.tile w)))
      (.inl (.inr (.save x.endAt w))) (dates (.store w))
  · exact atStep g (Channel.Image.rd (mem (.tile w))) (Channel.Image.wr (mem (.output (.x w))))
      (.inl (.inr (.arg x.endAt w))) (finish (.x w))
  exact atStep g (Channel.Image.rd (mem (.slot t))) (Channel.Image.wr (mem (.output f)))
    (.inl (.inr (.scalar x.endAt t f used))) (finish f)

#assert_proof_axioms atStep
#assert_proof_axioms actions
#print axioms actions
end SourceVisit
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
