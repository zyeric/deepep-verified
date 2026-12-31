import AMInspectEndRows

/-! The actual execution reads the packed source mask from this ticket.
Match the read to the logged event even when the reader skips it. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open EveningC.Reuse (Access)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {d c : D} {s : S} {r : R} {j i : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v}
open CommVerify.EventGraph (Execution)
open Native.Joint (Token Readout)
variable {cold : v.state 0 = Pair.initial B}
    {rel : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "ck" => checkMask p d c s r j i
local notation "bit" => Nat.testBit (Execution.readValue X ck) (Fin.val r)

theorem maskWord (run : LocalRun u cold rel X)
    (act : Access (v.channel c) d s r j .metadata i)
    {t : Nat} (tok : Token B c d s t j) :
    EveningC.Read (ordered (EveningC.SerialCut.program (_root_.W2.Stream.trace u.bytes cold p)) rel)
      X ck (.inl (d,.put c s j .mask)) (B.mask s d ((B.slice c).first s + t)).val := by
  obtain ⟨t',_,res,_⟩ := act.reservation cold (by decide) (Nat.lt_succ_self i)
  have eq := ticketUnique res.member tok.hit (res.ticket.trans tok.ticket.symm)
  subst t'
  have wire := (CommVerify.DeepEP.Normal.Chain.Packed.masked s _
      ((u.bytes d).pad s ((B.slice c).first s+t)) ((u.bytes d).legal s _ tok.index)).trans
    ((u.bytes d).matchesMask s _ tok.index)
  have data : (_root_.W2.Stream.trace u.bytes cold p).value (.inl (d,.put c s j .mask)) =
      (B.mask s d ((B.slice c).first s+t)).val :=
    (_root_.W2.Open.Landing.payload (u.bytes d) res .mask).trans wire
  rw [← data]
  exact run.reads ck (inspections (n := 0) cold p u ck ⟨d,c,s,r,j,i,act,rfl⟩).1

theorem maskControl (run : LocalRun u cold rel X) (done : v.Finished n)
    (act : Access (v.channel c) d s r j .metadata i) :
    (v.channel c).event d r i = some (.inspect s j (j%4) (X.readValue ck)) ∧
    bit = ((B.slice c).cfg d r).routed s j ∧
    (bit = false ↔ NoCopy v d c s r j i) ∧
    (bit = true ↔ EveningC.Taken v d n c s r j) := by
  obtain ⟨_,_,_,_,_,tok,row⟩ := inspectionRow cold done act
  have data := (maskWord run act tok).loaded
  have byMask : bit = ((B.slice c).cfg d r).routed s j := by
    rw [data,tok.route r]
  refine ⟨?_,byMask,?_,?_⟩
  · rw [data]
    exact (Native.routeOf row.path tok.hit tok.ticket).1
  · rw [byMask]
    exact skippedAtRow cold done act
  · rw [byMask]
    exact selectedAtRow cold done act

theorem maskBranches (run : LocalRun u cold rel X) (done : v.Finished n)
    (act : Access (v.channel c) d s r j .metadata i) :
    ∃ send land close report, Readout (v.channel c) d s r j n send land i close report ∧
      ((bit = false ∧ Native.Skips (v.channel c) d r s close j ∧ NoCopy v d c s r j i) ∨
       (bit = true ∧ ∃ b, i < b ∧ b < close ∧
         Native.Copies (v.channel c) d r s b j ∧ Native.Waits (v.channel c) d r s close j)) := by
  obtain ⟨_,send,land,close,report,_,row⟩ := inspectionRow cold done act
  refine ⟨send,land,close,report,row,?_⟩
  rw [(maskControl run done act).2.1]
  exact choiceAtRow row

#assert_proof_axioms maskWord
#assert_proof_axioms maskControl
#assert_proof_axioms maskBranches
#print axioms maskWord
#print axioms maskBranches
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
