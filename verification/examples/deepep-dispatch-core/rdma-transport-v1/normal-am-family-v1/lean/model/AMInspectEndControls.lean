import AMInspectEndProbe

/-! Bind the reader visit to the particular readout, with the
same absolute token, transport, check, copy and wait. -/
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

variable {t send land close report : Nat}

structure SameControls (a : Visit v d n) (c : D) (s : S) (r : R)
    (j t send land i close : Nat) : Prop where
  names : EveningC.Identifies a.row c s r j
  token : a.row.item.token = t
  submit : a.clock.send = send
  delivery : a.clock.land = land
  inspected : a.clock.inspect = i
  copied : Native.Copies (v.channel c) d r s a.clock.copy j
  waited : a.clock.wait = close
  complete : Native.Waits (v.channel c) d r s close j

theorem controlsOfVisit (tok : Token B c d s t j)
    (row : Readout (v.channel c) d s r j n send land i close report)
    {a : Visit v d n} (id : EveningC.Identifies a.row c s r j) :
    SameControls a c s r j t send land i close := by
  have origin := a.line.token
  have wire := a.line.wire
  rw [id.channel,id.sender,id.absolute] at origin wire
  have back := row.path.uniquePost _ wire.delivery
  have submit := wire.sent
  rw [back] at submit
  have see : Access (v.channel a.row.item.point.channel) d a.row.item.source a.row.r
      a.row.item.ticket .metadata a.clock.inspect := .inspect a.line.path.inspect
  have wait : Access (v.channel a.row.item.point.channel) d a.row.item.source a.row.r
      a.row.item.ticket .wait a.clock.wait := .wait a.line.path.wait
  rw [id.channel,id.sender,id.reader,id.absolute] at see wait
  have atCopy : Access (v.channel c) d s r j .copy a.clock.copy := by
    rw [a.line.action]
    exact .copy id.copy.event
  rcases row.path.route with ⟨off,_⟩|⟨_,b,_,_,cpy,last⟩
  · exact (Bool.false_ne_true (off.symm.trans id.copy.hit)).elim
  obtain ⟨_,ev⟩ := cpy.2.2
  refine ⟨id,(origin.same tok rfl rfl).2,row.path.uniqueSubmit _ submit,back,
    see.unique (.inspect row.path.inspect.2.2),?_,wait.unique (.wait last.2.2),last⟩
  rw [atCopy.unique (.copy ev)]
  exact cpy

#assert_proof_axioms controlsOfVisit
#print axioms controlsOfVisit
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
