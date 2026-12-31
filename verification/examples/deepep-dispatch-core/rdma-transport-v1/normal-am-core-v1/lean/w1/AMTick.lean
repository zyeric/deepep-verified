import AMKernel
import AMWrapSep
import AMSevenSep

/-! Inside one control tick, two distinct fields of the very same row
suffice to separate guarded and serial executions. Across two control
ticks, even the model preserving the five data dependencies is ambiguous. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Consistent Execution)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Event Posting Ended Issue emit fetch fill)
open EveningC.SerialCut (program execution prior)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

theorem ordinarySource {i j : Event p} (d : Depends p i j) :
    ¬ isOutput ((sch).addr i) := by
  cases d <;> exact fun h => h

theorem confined : ∀ i j, links u cold p i j → keepPO (program sch) isOutput i j := by
  rintro i j (b|d)
  · exact local_keep (program sch) isOutput i j b.1
  exact nonoutput_keep (s := sch) (ordinarySource u cold p d) (depTime u cold p d)

theorem sink {i j : Event p} (path : Chain (guarded u cold p) i j)
    (out : isOutput ((sch).addr i)) :
    (sch).addr i = (sch).addr j ∨ stamp sch i < stamp sch j := by
  have mono {x y} (edge : Chain (guarded u cold p) x y) : stamp sch x ≤ stamp sch y := by
    have t := edge.clock (guardedSub u cold p)
    unfold prior EveningC.SerialCut.lt at t
    unfold stamp
    omega
  induction path with
  | edge edge =>
    rcases edge with (b|d)|a
    · exact .inl b.1.2.1
    · exact False.elim (ordinarySource u cold p d out)
    exact .inr a.2.2
  | join a b l r =>
    rcases l out with eq|lt
    · rcases r ((congrArg isOutput eq).mp out) with eq'|lt
      · exact .inl (eq.trans eq')
      exact .inr (Nat.lt_of_le_of_lt (mono a) lt)
    exact .inr (Nat.lt_of_lt_of_le lt (mono b))

def Certified (R : Event p → Event p → Prop) (X : Execution (Event p) Nat) :=
  LocalRun u cold R X ∧ Paths u cold R X ∧ FamilyAt u cold R X

def Freedom (e : Ended v) (f g : F) :=
  let s := sch
  let R := guarded u cold p
  let a := emit p e f
  let b := fetch p e g
  let Y := least s R
  let Z := recause (execution s) (insert R b a)
  (program s).programOrder a b ∧ stamp s a = stamp s b ∧
    (s.addr a ≠ s.addr b) ∧ ¬ R a b ∧ ¬ Y.cause a b ∧ ¬ Y.cause b a ∧
    Z.cause b a ∧ ¬ Consistent (program s) Y ∧ ¬ Consistent (program s) Z ∧
    Certified u cold p R Y ∧ Certified u cold p R Z ∧ Cell Y = Cell Z

theorem freedom (e : Ended v) (f g : F) (ne : f ≠ g) :
    Freedom u cold p e f g := by
  let s := sch
  let R := guarded u cold p
  let a := emit p e f
  let b := fetch p e g
  have diff : s.addr a ≠ s.addr b := by
    intro eq
    have pair : (e.dest,f) = (e.dest,g) :=
      Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj eq)))
    exact ne (Prod.mk.inj pair).2
  have old : prior s a b := .inr ⟨rfl,Nat.lt_succ_self _⟩
  have time : stamp s a = stamp s b := rfl
  have drop : ¬ Chain R a b := by
    intro path
    rcases sink u cold p path trivial with eq|lt
    · exact diff eq
    exact Nat.ne_of_lt lt time
  have reverse : ¬ Chain R b a := fun path => EveningC.SerialCut.irrefl _
    (EveningC.SerialCut.trans old (path.clock (guardedSub u cold p)))
  have cover := generated u cold (guardedGenerate u cold p)
  have h := _root_.W2.Stream.spans u.bytes cold p
  have first := least_ok h (guardedSub u cold p) cover
  have other := inverted h (guardedSub u cold p) cover
    (x := a) (y := b) (fun eq => diff (congrArg s.addr eq)) drop
  exact ⟨old,time,diff,fun step => drop (.edge step),drop,reverse,other.2,
    fun ok => drop (ok.programOrderCausal old),
    fun ok => ok.causeIrrefl a (ok.causeTrans (ok.programOrderCausal old) other.2),
    guardedRun u cold first,guardedRun u cold other.1,rfl⟩

theorem acrossGap (e : Ended v) (q : Issue v) (gap : e.last < q.start) (f : F) :
    let Y := prune (program sch) isOutput (execution sch)
    let Z := promote (program sch) isOutput (execution sch)
    let R := links u cold p
    SplitAt sch R Y Z (fetch p e f) (fill p q f) e.last q.start ∧
    Certified u cold p R Y ∧ LocalRun u cold R Z ∧ Paths u cold R Z ∧
    ¬ NoBack sch Z ∧ ¬ Across sch R := by
  have sep := outputSeparation u cold p e q gap (confined u cold p) f
  have gen := linksGenerate u cold p
  obtain ⟨r,data⟩ := paths u cold gen sep.smaller
  obtain ⟨r',data'⟩ := paths u cold gen sep.reversed
  have bad := fun good => sep.noFamily ⟨_,r'.clock.mpr good⟩
  exact ⟨sep,⟨r,data,sep.family⟩,r',data',bad,fun good =>
    bad ((across_iff (_root_.W2.Stream.spans u.bytes cold p) (linksSub u cold p)
      (generated u cold gen)).mpr good _ sep.reversed)⟩

#assert_proof_axioms ordinarySource
#assert_proof_axioms confined
#assert_proof_axioms sink
#assert_proof_axioms freedom
#assert_proof_axioms acrossGap
#print axioms freedom
end Q1.Progress.Output.Dispatch.Late.Night.AM
