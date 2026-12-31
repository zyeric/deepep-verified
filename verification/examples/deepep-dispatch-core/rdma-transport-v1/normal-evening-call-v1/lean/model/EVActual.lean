import EVRealized

/-! Only the raw scheduler, visibility and legality conditions enter
the actual-run direction. Existence of a continuation is a different
statement: its witness w may depend on the retained prefix. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 38000000

variable {B : Launch} {v w : Pair.Trace B} {m n k : Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B)

def Post (h : Provider v m) (first : First v m) :=
  let z := W2.Rise.model u fit h first.1
  let a := W2.Full.Canon.cells u h.cold m
  let x := Retag.layered fit h first.1 a
  ModelAt u fit h first.1 a x ∧ Retag.Relates fit h first.1 z x ∧ Retag.Transport z x ∧
    ∃ H Y, Realized z (Posting.now v) H Y

structure Arrived (v : Pair.Trace B) (m : Nat) : Prop where
  progress : ProgressTo v m
  result : Post u fit (progress.readings m) progress.first

theorem postOfFinanced (h : Provider v m) (first : First v m)
    (fin : Financed u fit v m) : Post u fit h first := by
  obtain ⟨_,_,strong,⟨H,Y,g⟩,model,same,t⟩ := fin
  exact ⟨model,same,t,H,Y,realize (share strong g)⟩

theorem arrive (prog : ProgressTo v m) : Arrived u fit v m := by
  have h := prog.readings m
  have fin := ((financedRun u h.cold fit).same m).mpr (Night.build u fit h prog.first)
  exact ⟨prog,postOfFinanced u fit h prog.first fin⟩

theorem arrived_iff (m : Nat) : Arrived u fit v m ↔ Financed u fit v m := by
  constructor
  · intro a
    obtain ⟨model,related,t,H,Y,g⟩ := a.result
    exact ⟨a.progress.readings m,a.progress.first,g.strength,⟨H,Y,g.recorded⟩,model,related,t⟩
  intro fin
  obtain ⟨_,_,strong,⟨H,Y,g⟩,model,related,t⟩ := fin
  exact ⟨strong.fixed.base.endpoint.progress,model,related,t,H,Y,realize (share strong g)⟩

include cold in
theorem actual (scheduled : RetryService v) (visible : SettledSamples v)
    (reads : ReadsLegal v) :
    ∃ m, Arrived u fit v m ∧ (∀ j, Arrived u fit v j → j = m) ∧
      ∀ k, (v.Finished k ↔ m ≤ k) ∧ (Online.packed v k = (m,.accepted) ↔ m ≤ k) := by
  obtain ⟨m,prog,unique⟩ := (progression_iff cold).mp ⟨scheduled,visible,reads⟩
  have end0 := arrive u fit prog
  refine ⟨m,end0,fun j h => unique j h.progress,fun k => ⟨(prog.first.iff cold k).symm,?_⟩⟩
  rw [decision cold k m]
  exact ⟨And.left,fun le => ⟨le,prog.first,prog.readings m⟩⟩

include cold in
theorem schedule_iff :
    RetryService v ∧ SettledSamples v ∧ ReadsLegal v ↔ ∃ m, Arrived u fit v m := by
  constructor
  · rintro ⟨a,b,c⟩
    obtain ⟨m,end0,_⟩ := actual u fit cold a b c
    exact ⟨m,end0⟩
  rintro ⟨_,g⟩
  exact ⟨g.progress.service,g.progress.settling,(prefixes_iff cold).mpr g.progress.readings⟩

include cold in
theorem prefix_iff (n : Nat) :
    Checked v n ↔ ∃ w m, Viability.PairedSame v w n ∧ Arrived u fit w m := by
  rw [extension_iff cold n]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => ⟨arrive u fit,Arrived.progress⟩

include cold in
theorem step_iff (n : Nat) (c : D) :
    Checked v n ∧ Unfinished v n c ↔ ∃ w m i, Move v w n c ∧ Arrived u fit w m ∧
      FirstChange (w.channel c).cut n i ∧ i < m ∧ Native.Joint.Advance w c i := by
  rw [escape_iff cold n]
  constructor
  · rintro ⟨w,m,i,step,prog,rest⟩
    exact ⟨w,m,i,step,arrive u fit prog,rest⟩
  rintro ⟨w,m,i,step,win,rest⟩
  exact ⟨w,m,i,step,win.progress,rest⟩

#assert_proof_axioms postOfFinanced
#assert_proof_axioms arrive
#assert_proof_axioms arrived_iff
#assert_proof_axioms actual
#assert_proof_axioms schedule_iff
#assert_proof_axioms prefix_iff
#assert_proof_axioms step_iff
#print axioms actual
#print axioms step_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
