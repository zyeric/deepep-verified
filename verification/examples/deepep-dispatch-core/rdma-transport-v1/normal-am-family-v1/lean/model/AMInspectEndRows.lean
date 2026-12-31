import AMGateWitness

/-! Recover the actual report crossing of an arbitrary check, including
a final generation with no subsequent overwrite or credit grant. -/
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
open Native.Joint (Token Readout)

theorem inspectionRow (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
    (act : Access (v.channel c) d s r j .metadata i) :
    ∃ t send land close report, Token B c d s t j ∧
      Readout (v.channel c) d s r j n send land i close report := by
  obtain ⟨t,_,res,_⟩ := act.reservation cold (by decide) (Nat.lt_succ_self i)
  have hi : j < (B.slice c).total d s := by
    rw [← res.ticket]
    exact (B.slice c).ticket_lt res.member
  have init := Native.coldChannel v cold c
  obtain ⟨send,land,b,close,report,row⟩ :=
    Native.Joint.readout (u := v.channel c) (d := d) (s := s) (r := r) (q := j) (N := n)
      init (Nat.lt_of_lt_of_eq hi ((done.complete c).reports d r s).symm)
  have eq : i = b := act.unique (.inspect row.path.inspect.2.2)
  subst b
  exact ⟨t,send,land,close,report,Native.Joint.token res.member res.ticket,row⟩

def NoCopy (v : Pair.Trace B) (d c : D) (s : S) (r : R) (j i : Nat) :=
  ∀ op k, Access (v.channel c) d s r j op k → op = .metadata ∧ k = i

theorem choiceAtRow {send land close report : Nat}
    (row : Readout (v.channel c) d s r j n send land i close report) :
    (((B.slice c).cfg d r).routed s j = false ∧ Native.Skips (v.channel c) d r s close j ∧
      NoCopy v d c s r j i) ∨
    (((B.slice c).cfg d r).routed s j = true ∧ ∃ b, i < b ∧ b < close ∧
      Native.Copies (v.channel c) d r s b j ∧ Native.Waits (v.channel c) d r s close j) := by
  rcases row.path.route with ⟨off,_,skip⟩|selected
  · refine .inl ⟨off,skip,?_⟩
    intro op k act
    cases op with
    | metadata => exact ⟨rfl,act.unique (.inspect row.path.inspect.2.2)⟩
    | copy | wait =>
      have hit : ((B.slice c).cfg d r).routed s j = true := act.demand row.path c
      exact (Bool.false_ne_true (off.symm.trans hit)).elim
  exact .inr selected

theorem selectedAtRow (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
    (act : Access (v.channel c) d s r j .metadata i) :
    ((B.slice c).cfg d r).routed s j = true ↔ EveningC.Taken v d n c s r j := by
  obtain ⟨_,_,_,_,_,_,row⟩ := inspectionRow cold done act
  rw [EveningC.takenAtDone cold done.complete]
  exact ⟨fun on => ⟨row.path.inspect.live.2.2.2,on⟩,And.right⟩

theorem skippedAtRow (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
    (act : Access (v.channel c) d s r j .metadata i) :
    ((B.slice c).cfg d r).routed s j = false ↔ NoCopy v d c s r j i := by
  obtain ⟨_,_,_,_,_,_,row⟩ := inspectionRow cold done act
  rcases choiceAtRow row with ⟨off,_,none⟩|⟨on,b,_,_,copy,_⟩
  · exact ⟨fun _ => none,fun _ => off⟩
  obtain ⟨_,ev⟩ := copy.2.2
  exact ⟨fun off => (Bool.false_ne_true (off.symm.trans on)).elim,fun none => by
    have impossible := (none .copy b (.copy ev)).1
    cases impossible⟩

#assert_proof_axioms inspectionRow
#assert_proof_axioms choiceAtRow
#assert_proof_axioms selectedAtRow
#assert_proof_axioms skippedAtRow
#print axioms inspectionRow
#print axioms choiceAtRow
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
