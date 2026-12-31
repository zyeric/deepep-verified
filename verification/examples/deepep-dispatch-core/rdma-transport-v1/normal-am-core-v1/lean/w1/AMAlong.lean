import AMImage

/-! The correspondence of named accesses transports typed observations
and all conflicting pairs. Both sides retain their own cause relation. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event)
open EveningC.SerialCut (program)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 21000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {s : Source v n u} {cold : v.state 0 = Pair.initial B} {p : Posting v}
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {i j : Event p} {e f : s.g.E}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "orig" => ordered (program sch) R

theorem numbers (run : LocalRun u cold R X) (a : Image p s i e) :
    ((sch).access i = .read → X.readValue i = s.g.x.readValue e ∧
        Image p s (X.readsFrom i) (s.g.x.readsFrom e)) ∧
    ((sch).access i = .write → (sch).value i = s.g.p.writeValue e) := by
  cases a with
  | rd x =>
    have left := (x.logical run).1
    have right := (x.physical s).1
    refine ⟨fun _ => ⟨left.loaded.trans right.loaded.symm,?_⟩,?_⟩
    · rw [left.source,right.source]
      exact .wr x
    intro wr
    have bad := left.read.symm.trans wr
    contradiction
  | wr x =>
    have left := (x.logical run).1
    have right := (x.physical s).1
    refine ⟨?_,fun _ => left.stored.trans right.stored.symm⟩
    intro rd
    have bad := left.write.symm.trans rd
    contradiction

theorem nameOf (run : LocalRun u cold R X) (a : Image p s i e) :
    ∃ key : Key, key.reached v n ∧ (sch).addr i = key.logical ∧ s.g.p.address e = key.provider s := by
  cases a with
  | rd x =>
    have l := x.logical run
    have r := x.physical s
    exact ⟨x.name,x.reached,l.1.same.symm.trans l.2,r.1.same.symm.trans r.2⟩
  | wr x => exact ⟨x.name,x.reached,(x.logical run).2,(x.physical s).2⟩

theorem addresses (run : LocalRun u cold R X) (sep : Separates s)
    (a : Image p s i e) (b : Image p s j f) :
    (sch).addr i = (sch).addr j ↔ s.g.p.address e = s.g.p.address f := by
  obtain ⟨x,rx,lx,px⟩ := nameOf run a
  obtain ⟨y,ry,ly,py⟩ := nameOf run b
  rw [lx,ly,px,py,sep.alias rx ry]

theorem delegated (g : FieldOrder.Builds u cold p R) (ok : Consistent orig X)
    (sep : Separates s) (a : Image p s i e) (b : Image p s j f) :
    (X.coherence i j ↔ s.g.x.coherence e f) ∧
    (conflict (program sch) i j → (X.cause i j ↔ s.g.x.cause e f)) := by
  have run := (FieldOrder.fromBuilds u cold p g ok).1
  have ok0 := s.g.ok
  have rr (x : Port v n) : (sch).access (x.rd p) = .read := (x.logical run).1.read
  have offLeft (x : Port v n) (j f) : X.coherence (x.rd p) j ↔ s.g.x.coherence (x.read s) f := by
    constructor
    · intro h
      have bad := (rr x).symm.trans (ok.coherenceTyped h).1
      contradiction
    intro h
    have bad := (x.physical s).1.read.symm.trans (ok0.coherenceTyped h).1
    contradiction
  cases a with
  | rd x =>
    cases b with
    | rd y =>
      refine ⟨offLeft _ _ _,?_⟩
      rintro ⟨_,⟨w,_⟩|⟨_,w⟩⟩
      · have bad := (rr x).symm.trans w; contradiction
      · have bad := (rr y).symm.trans w; contradiction
    | wr y =>
      have pair := Port.fieldProject x y g ok sep
      refine ⟨offLeft _ _ _,fun edge => ?_⟩
      have same := pair.1.alias.2.1.mp edge.1
      exact ((pair.1.paired same).compare (pair.2.paired same)).rw
  | wr x =>
    cases b with
    | rd y =>
      have pair := Port.fieldProject x y g ok sep
      refine ⟨?_,fun edge => ?_⟩
      · constructor
        · intro h
          have bad := (rr y).symm.trans (ok.coherenceTyped h).2.1
          contradiction
        intro h
        have bad := (y.physical s).1.read.symm.trans (ok0.coherenceTyped h).2.1
        contradiction
      have same := pair.1.alias.2.2.mp edge.1
      exact ((pair.1.paired same).compare (pair.2.paired same)).wr
    | wr y =>
      have pair := Port.fieldProject x y g ok sep
      refine ⟨(pair.1.co ok).trans (pair.2.co ok0).symm,fun edge => ?_⟩
      have same := pair.1.slot.mp edge.1
      exact ((pair.1.paired same).compare (pair.2.paired same)).ww

theorem transferLocal (g : FieldOrder.Builds u cold p R) (ok : Consistent orig X)
    (sep : Separates s) (a : Image p s i e) (b : Image p s j f)
    (edge : localOrder (program sch) i j) : s.g.x.cause e f :=
  ((delegated g ok sep a b).2 edge.2).mp ((FieldOrder.covers u cold p g i j edge).causal ok)

#assert_proof_axioms numbers
#assert_proof_axioms nameOf
#assert_proof_axioms addresses
#assert_proof_axioms delegated
#assert_proof_axioms transferLocal
#print axioms delegated
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
