import NWEndpoint
import NWMask

/-! The scanner and success criterion select m. The graph is fixed
at m, BEFORE quantifying over executions, prefixes, fields or clients.
The layered witness is explicitly related, never substituted for z. -/
namespace Q1.Progress.Output.Dispatch.Late.Night
open Entrance PrefixData
open Q1.Progress.Evening (Provider)
open CommVerify.EventGraph (Consistent Execution)
open EveningC.SerialCut (program execution)
open _root_.W2.Stream (Posting Event prefixAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    {v : Pair.Trace B} (cold : v.state 0 = Pair.initial B)

def Success (v : Pair.Trace B) (m : Nat) :=
  ∃ h : Provider v m, ∃ first : First v m,
    let z := W2.Rise.model u fit h first.1
    let a := W2.Full.Canon.cells u h.cold m
    let x := Retag.layered fit h first.1 a
    Endpoint z ∧ ModelAt u fit h first.1 a x ∧
      Retag.Relates fit h first.1 z x ∧ Retag.Transport z x

theorem build {m : Nat} (h : Provider v m) (first : First v m) :
    Success u fit v m := by
  have main := endpoint u fit h first
  obtain ⟨old,relation⟩ := Retag.canonical (u := u) fit h first.1
  exact ⟨h,first,main,old,relation,Retag.transport relation main.data.timing⟩

include cold in
theorem accepted (fuel m : Nat) :
    Online.packed v fuel = (m,.accepted) ↔ m ≤ fuel ∧ Success u fit v m := by
  rw [decision cold]
  constructor
  · rintro ⟨le,first,p⟩
    exact ⟨le,build u fit p first⟩
  rintro ⟨le,p,first,_⟩
  exact ⟨le,first,p⟩

include cold in
theorem criterion :
    (RetryService v ∧ SettledSamples v ∧ ReadsLegal v) ↔ ∃ m, Success u fit v m := by
  rw [← eventual cold]
  exact exists_congr fun m => (accepted u fit cold m m).trans
    ⟨And.right,fun ok => ⟨Nat.le_refl _,ok⟩⟩

structure Unified (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) : Prop where
  safety : OpenRun u v cold
  records : Report u fit v cold
  data : ∀ p : Posting v,
    let s := _root_.W2.Stream.trace u.bytes cold p
    Consistent (program s) (execution s) ∧ Run u cold (execution s) ∧
    (∀ X, Consistent (program s) X → Run u cold X) ∧
    (∀ X, Consistent (_root_.W2.Mask.program (program s) (_root_.W2.Stream.active s)) X →
      Run u cold X) ∧
    ∀ k Y, Consistent (prefixAt u.bytes cold p k) Y → Exact (v := v) u k (Cell Y k)
  scanner : ∀ fuel m, Online.packed v fuel = (m,.accepted) ↔ m ≤ fuel ∧ Success u fit v m
  scheduler : RetryService v ∧ SettledSamples v ∧ ReadsLegal v ↔ ∃ m, Success u fit v m
  fair : v.Fair ∧ ReadsLegal v ↔ ∃ m, Success u fit v m
  earliest : ∀ m, Success u fit v m ↔ First v m ∧ Provider v m
  completions : ∀ k, Provider v k ∧ v.Finished k ↔ ∃ m, m ≤ k ∧ Success u fit v m

theorem unified : Unified u fit v cold := by
  obtain ⟨openRun0,all⟩ := allRuns u cold
  have fair : v.Fair ∧ ReadsLegal v ↔ ∃ m, Success u fit v m := by
    rw [rawFair_iff,and_assoc,criterion u fit cold]
  refine ⟨openRun0,report u fit cold,all,accepted u fit cold,criterion u fit cold,fair,?_,?_⟩
  · intro m
    exact ⟨fun ⟨p,first,_⟩ => ⟨first,p⟩,fun ⟨first,p⟩ => build u fit p first⟩
  intro k
  constructor
  · rintro ⟨ready,done⟩
    obtain ⟨m,s⟩ := fair.mp ((terminal_iff cold).mpr ⟨k,done,ready⟩)
    refine ⟨m,?_,s⟩
    obtain ⟨_,first,_⟩ := s
    exact first.2 k done
  rintro ⟨m,le,_,first,main,_⟩
  exact ⟨main.progress.readings k,(first.iff cold k).mp le⟩

theorem endToEnd (size : Within B) :
    (∃ m, Success u size.fits (Native.Joint.Execute.actual B) m) ∧
    (∀ w : Pair.Trace B, ∀ init : w.state 0 = Pair.initial B, Unified u size.fits w init) ∧
    ∀ f : Nat → Choice, Unified u size.fits (play B f) rfl ∧
      (RetryService (play B f) ∧ SettledSamples (play B f) ∧ Accepted B f ↔
        ∃ m, Success u size.fits (play B f) m) := by
  obtain ⟨one,all⟩ := Client.allThree u size
  let actual := Native.Joint.Execute.actual B
  have good := (all actual rfl).2.mpr one
  refine ⟨(unified u size.fits (v := actual) rfl).fair.mp good,
    fun _ init => unified u size.fits init,?_⟩
  intro f
  have proof := unified u size.fits (v := play B f) rfl
  have agree : Accepted B f ↔ ReadsLegal (play B f) := accepted_iff (v := play B f) rfl
  exact ⟨proof,by rw [agree,proof.scheduler]⟩

#assert_proof_axioms build
#assert_proof_axioms accepted
#assert_proof_axioms criterion
#assert_proof_axioms unified
#assert_proof_axioms endToEnd
#print axioms endToEnd
end Q1.Progress.Output.Dispatch.Late.Night
