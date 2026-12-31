import AMAligned
import AMGuard

/-! One launch, one trace, one graph at the first successful cut. All
open-run conclusions stand separately and do not require a size bound. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Execution Consistent)
open Entrance PrefixData
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Event Posting byCut active prefixAt)
open EveningC.SerialCut (program execution prior)
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000
local notation "maskP" => _root_.W2.Mask.program

variable {B : Launch} (u : DLayout.SharedInput B) {v : Pair.Trace B}
    (cold : v.state 0 = Pair.initial B)

structure Stream (q : Posting v) : Prop where
  raw : ∀ S, ∀ Y : Execution (Event q) Nat,
    let s := _root_.W2.Stream.trace u.bytes cold q
    Consistent (ordered (program s) S) Y → Tables u cold Y ∧
      (Generates u cold q S → LocalRun u cold S Y ∧ Paths u cold S Y)
  cut : ∀ k S, ∀ Y : Execution (Event q) Nat,
    Consistent (ordered (prefixAt u.bytes cold q k) S) Y → Exact (v := v) u k (Cell Y k)
  projectedCut : ∀ k S, ∀ Y : Execution (Event q) Nat,
    let s := _root_.W2.Stream.trace u.bytes cold q
    let P := maskP (ordered (program s) S) (byCut s k)
    (∀ i j, links u cold q i j → S i j) → Consistent P Y →
      FixedReads P s Y ∧ ∀ e : _root_.W2.Stream.Ended v, e.last < k →
        ∀ t w f, Path u q P Y e t w f
  unrestricted : ∀ S,
    let s := _root_.W2.Stream.trace u.bytes cold q
    Generates u cold q S → (∀ i j, S i j → prior s i j) →
      ((∀ Y, Consistent (ordered (program s) S) Y →
        LocalRun u cold S Y ∧ Paths u cold S Y ∧ FamilyAt u cold S Y) ↔ Across s S)
  minimal : let s := _root_.W2.Stream.trace u.bytes cold q
            let S := links u cold q
            let X := least s S
            LocalRun u cold S X ∧ Paths u cold S X ∧ FamilyAt u cold S X ∧
            ∀ Y, Consistent (ordered (program s) S) Y → ∀ i j, X.cause i j → Y.cause i j
  allGuarded :
    let s := _root_.W2.Stream.trace u.bytes cold q
    let S := guarded u cold q
    (∃ Y, Consistent (ordered (program s) S) Y) ∧
    ∀ Y, Consistent (ordered (program s) S) Y →
      LocalRun u cold S Y ∧ Paths u cold S Y ∧ FamilyAt u cold S Y

theorem stream (q : Posting v) : Stream u cold q := by
  have g := guardedGenerate u cold q
  have sub := guardedSub u cold q
  exact ⟨fun _ _ ok => ⟨tables u cold ok,fun gen => paths u cold gen ok⟩,
    fun _ _ _ ok => (unorderedFinite u cold ok).2,
    fun _ _ _ direct ok => generatedCut u cold direct ok,
    fun _ gen within0 => universal_iff u cold gen within0,
    leastRun u cold (linksGenerate u cold q) (linksSub u cold q),
    ⟨⟨_,(leastRun u cold g sub).1.valid⟩,fun _ ok => guardedRun u cold ok⟩⟩

structure Open (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) : Prop where
  control : OpenRun u v cold
  data : ∀ q : Posting v, Stream u cold q
  ready : OneReady v ↔ ∃ m, v.Finished m
  schedule : OneReady v ↔ RetryService v ∧ SettledSamples v
  guards : (∀ i, Guard v i) ↔ ReadsLegal v
  finite : ∀ n, Checked v n ↔ Provider v n
  canMove : ∀ n c, Checked v n ∧ Unfinished v n c ↔ ∃ z, Move v z n c ∧ Checked z (n+1)
  canEscape : ∀ n c, Checked v n ∧ Unfinished v n c ↔ Escape v n c
  canExtend : ∀ n, Checked v n ↔ ∃ z m, Viability.PairedSame v z n ∧ ProgressTo z m
  online : ∀ fuel m, Online.packed v fuel = (m,.accepted) ↔ m ≤ fuel ∧ First v m ∧ Checked v m

theorem openAll : Open u v cold := by
  refine ⟨openRun u cold,stream u cold,oneReady_iff cold,raw_iff cold,guards_iff cold,
    checked_iff cold,immediate_iff cold,escape_iff cold,extension_iff cold,?_⟩
  intro fuel m
  rw [decision cold,checked_iff cold m]

variable (fit : ∀ d, Output.Evening.Fits B d)

def Built (v : Pair.Trace B) (m : Nat) :=
  ∃ h : Provider v m, ∃ first : First v m,
    let z := W2.Rise.model u fit h first.1
    let a := W2.Full.Canon.cells u h.cold m
    let x := Retag.layered fit h first.1 a
    AllAt z ∧ ModelAt u fit h first.1 a x ∧
      Retag.Relates fit h first.1 z x ∧ Retag.Transport z x

theorem built_iff (m : Nat) : Built u fit v m ↔ Success u fit v m := by
  constructor
  · rintro ⟨h,first,main,rest⟩
    exact ⟨h,first,main.endpoint,rest⟩
  rintro ⟨h,first,main,rest⟩
  exact ⟨h,first,allAt _ main,rest⟩

structure Total (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) : Prop where
  safety : Open u v cold
  report : Report u fit v cold
  accepted : ∀ fuel m, Online.packed v fuel = (m,.accepted) ↔ m ≤ fuel ∧ Built u fit v m
  original : ∀ m, Built u fit v m ↔ Success u fit v m
  atFirst : ∀ m, Built u fit v m ↔ First v m ∧ Checked v m
  progress : OneReady v ∧ (∀ i, Guard v i) ↔ ∃ m, Built u fit v m
  scheduler : RetryService v ∧ SettledSamples v ∧ ReadsLegal v ↔ ∃ m, Built u fit v m
  terminal : ∀ n, Checked v n ∧ v.Finished n ↔ ∃ m, m ≤ n ∧ Built u fit v m
  unique : ∀ m n, Built u fit v m → Built u fit v n → m = n

theorem total : Total u fit v cold := by
  have base := unified u fit cold
  have eq (m) := built_iff (v := v) u fit m
  have atM (m) := (eq m).trans (successAt_iff u fit cold m).symm
  refine ⟨openAll u cold,base.records,?_,eq,atM,
    (success_iff u fit cold).trans (exists_congr eq).symm,
    base.scheduler.trans (exists_congr eq).symm,?_,?_⟩
  · intro fuel m
    rw [base.scanner,eq]
  · intro n
    rw [checked_iff cold n,base.completions]
    exact exists_congr fun m => and_congr_right fun _ => (eq m).symm
  intro m n a b
  have x := ((atM m).mp a).1
  have y := ((atM n).mp b).1
  exact Nat.le_antisymm (x.2 _ y.1) (y.2 _ x.1)

theorem endToEnd (size : Within B) :
    (∃ m, Built u size.fits (Native.Joint.Execute.actual B) m) ∧
    (∀ w : Pair.Trace B, ∀ init : w.state 0 = Pair.initial B, Total u size.fits w init) ∧
    ∀ f : Nat → Choice, Total u size.fits (play B f) rfl ∧
      (OneReady (play B f) ∧ Accepted B f ↔
        ∃ m, Built u size.fits (play B f) m) := by
  obtain ⟨⟨m,main⟩,_,_⟩ := Night.endToEnd u size
  refine ⟨⟨m,(built_iff u size.fits m).mpr main⟩,fun _ init => total u init size.fits,?_⟩
  intro f
  have result := total (v := play B f) u rfl size.fits
  have reads : Accepted B f ↔ ReadsLegal (play B f) := accepted_iff (v := play B f) rfl
  exact ⟨result,by rw [← result.progress,result.safety.guards,reads]⟩

#assert_proof_axioms stream
#assert_proof_axioms openAll
#assert_proof_axioms built_iff
#assert_proof_axioms total
#assert_proof_axioms endToEnd
#print axioms endToEnd
end Q1.Progress.Output.Dispatch.Late.Night.AM
