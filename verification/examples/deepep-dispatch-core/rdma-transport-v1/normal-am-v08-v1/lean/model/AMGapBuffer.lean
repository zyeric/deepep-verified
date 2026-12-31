import AMGapClosed
import AMDelay

/-! A single owner's private buffer is rewritten on every copy.
Only the first two copies can witness a gap. Neither issue needs
to have been posted, and the second one need not complete. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
open CommVerify.DeepEP.Normal (F)
open EveningC.SerialCut (prior)
open _root_.W2.Stream (Event Posting Issue buffer fill pull actualCopy)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {i j : Issue v} {f : F} {a : Event p}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

include cold in
theorem previousIssue (x : Issue v) {q : Nat} (before : q < x.j) :
    ∃ y : Issue v, y.owner = x.owner ∧ y.j = q := by
  have atCopy : q < issued (v.channel x.item.point.channel) x.d x.r x.start :=
    Nat.lt_of_lt_of_eq before x.action.index.symm
  obtain ⟨_,_,_,_,action⟩ :=
    copyOfIssued (u := v.channel x.item.point.channel) (congrFun cold _) atCopy
  obtain ⟨y,own,num,_⟩ := actualCopy (v := v) action
  exact ⟨y,own,num⟩

theorem bufferWriter (wr : (sch).access a = .write)
    (loc : (sch).addr (fill p i f) = (sch).addr a) :
    ∃ x : Issue v, i.owner = x.owner ∧ a = fill p x f := by
  rcases a with b|c|d|e|g
  · cases loc
  · rcases c with ⟨x,h⟩|r
    · have cell : (i.owner,f) = (x.owner,h) := Sum.inl.inj (Sum.inr.inj loc)
      obtain ⟨own,rfl⟩ := Prod.mk.inj cell
      exact ⟨x,own,rfl⟩
    cases wr
  · cases loc
  · cases loc
  cases loc

theorem bufferTime (same : i.owner = j.owner) (f : F) :
    prior sch (fill p i f) (fill p j f) ↔ i.j < j.j :=
  bankWW (buffer u.bytes v) (i,f) (j,f) (congrArg (fun x => (x,f)) same)

theorem bufferPlace (same : i.owner = j.owner) (f : F) :
    (sch).addr (fill p i f) = (sch).addr (fill p j f) :=
  congrArg Sum.inr (congrArg Sum.inl (congrArg (fun x => (x,f)) same))

theorem bufferInitial (x : Issue v) (g : F) :
    ¬ HasEarlier sch (fill p x g) ↔ x.j = 0 := by
  constructor
  · intro initial
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_of_not_lt
    intro pos
    obtain ⟨y,own,zero⟩ := previousIssue cold x pos
    exact initial ⟨fill p y g,rfl,bufferPlace u cold p own g,
      (bufferTime u cold p own g).mpr (by omega)⟩
  rintro zero ⟨w,wr,loc,lt⟩
  obtain ⟨y,own,rfl⟩ := bufferWriter u cold p wr loc.symm
  have less := (bufferTime u cold p own.symm g).mp lt
  omega

theorem bufferNext (same : i.owner = j.owner) (g : F) :
    NextWriter sch (fill p i g) (fill p j g) ↔ i.j + 1 = j.j := by
  constructor
  · intro pair
    have lt := (bufferTime u cold p same g).mp pair.time
    apply Nat.le_antisymm lt
    apply Nat.le_of_not_lt
    intro skip
    obtain ⟨k,own,index⟩ := previousIssue cold j skip
    have left := same.trans own.symm
    exact pair.adjacent ⟨fill p k g,rfl,bufferPlace u cold p left g,
      (bufferTime u cold p left g).mpr (by omega),(bufferTime u cold p own g).mpr (by omega)⟩
  intro step
  refine ⟨rfl,rfl,bufferPlace u cold p same g,(bufferTime u cold p same g).mpr (by omega),?_⟩
  rintro ⟨w,wr,loc,l,r⟩
  obtain ⟨k,own,rfl⟩ := bufferWriter u cold p wr loc
  have lo := (bufferTime u cold p own g).mp l
  have hi := (bufferTime u cold p (own.symm.trans same) g).mp r
  omega

theorem bufferSource (rd : (sch).access a = .read) :
    (sch).fromWrite a = fill p i f ↔ a = pull p i f := by
  refine ⟨?_,fun eq => by subst a; rfl⟩
  intro src
  rcases a with b|c|d|e|g
  · cases src
  · rcases c with w|⟨x,h⟩
    · cases rd
    have eq : (x,h) = (i,f) := Sum.inl.inj (Sum.inl.inj (Sum.inr.inj src))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl
  · cases src
  · cases src
  cases src

theorem bufferServed (x : Issue v) (g : F) :
    Supplies sch (Used p) (fill p x g) ↔ Deps.Served x := by
  constructor
  · rintro ⟨r,used,eq⟩
    cases used with
    | buffer e h =>
      have pair : (e.issue,h) = (x,g) := Sum.inl.inj (Sum.inl.inj (Sum.inr.inj eq))
      exact ⟨e,(Prod.mk.inj pair).1⟩
    | _ => cases eq
  rintro ⟨e,rfl⟩
  exact ⟨pull p e.issue g,.buffer e g,rfl⟩

theorem bufferGap_iff (same : i.owner = j.owner) (g : F) :
    FirstGap sch (Used p) (fill p i g) (fill p j g) ↔
      i.j = 0 ∧ j.j = 1 ∧ ¬ Deps.Served i := by
  rw [traceGap_iff,bufferInitial,bufferNext u cold p same,bufferServed]
  constructor
  · rintro ⟨next,zero,_,miss⟩
    exact ⟨zero,by omega,miss⟩
  rintro ⟨zero,one,miss⟩
  exact ⟨by omega,zero,⟨pull p i g,rfl,rfl⟩,miss⟩

theorem bufferChoice_iff (h : NextWriter sch (fill p i f) (fill p j f)) :
    ChoiceAt sch (fill p i f) (fill p j f) a ↔ a = fill p j f ∨ a = pull p i f := by
  unfold ChoiceAt
  rw [h.source (_root_.W2.Stream.spans u.bytes cold p)]
  constructor
  · exact fun x => x.imp id (fun m => (bufferSource u cold p m.1).mp m.2)
  rintro (eq|eq)
  · exact .inl eq
  subst a
  exact .inr ⟨rfl,rfl⟩

#assert_proof_axioms previousIssue
#assert_proof_axioms bufferWriter
#assert_proof_axioms bufferTime
#assert_proof_axioms bufferPlace
#assert_proof_axioms bufferInitial
#assert_proof_axioms bufferNext
#assert_proof_axioms bufferSource
#assert_proof_axioms bufferServed
#assert_proof_axioms bufferGap_iff
#assert_proof_axioms bufferChoice_iff
#print axioms bufferGap_iff
#print axioms bufferChoice_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
