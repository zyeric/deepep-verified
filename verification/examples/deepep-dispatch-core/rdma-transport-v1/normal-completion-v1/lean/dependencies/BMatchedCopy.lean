import BVoteIndex

/-! Reader zero and reader seven on the original measured history.
NVL and RDMA slots have independent indices. -/
namespace Q1.Progress.Native.Joint.Mapping.Archive
open Routed (recorded)
open Observe (Journal Journey Positions line)
open CreditBridge
open ForwardCredit.Pipeline (localOp Receipt)
variable {v : Pair.Trace recorded} {log : Journal} {x : Stamp} {clock : Positions}
  {c : D} {fs : List Lift.Global} {t : Lift.P}

def Slot (u : Run (recorded.slice c)) (clock : Positions) (fs : List Lift.Global) :=
  let i := clock.sevenCopy
  let slot := (line u i).past.seven.tail%4
  let lane := u.owner 0 7 i
  slot = lane.nvlTail%4 ∧
  ∃ p f act z, Lift.Occurs u c 0 i 0 fs p f act z ∧
    localOp 7 act = .upstream (.reader 7 (.copyToNvl 0 0 slot)) ∧
    CommVerify.RingProtocol.Grant 4 lane.nvlTail lane.nvlHead
      (ForwardCredit.Pipeline.Receipt ((recorded.slice c).policy 0) f 7 lane.nvlHead)

structure Matched (log : Journal) (v : Pair.Trace recorded) (c : D) (x : Stamp)
    (clock : Positions) (fs : List Lift.Global) : Prop where
  native : Journey log v c x clock
  aligned : Aligned recorded c (v.channel c) 0 0 log.cut 4 0 x fs
  votes : PairedVotes (c := c) (v.channel c) x clock fs
  first : Lift.ReaderOccurrence (v.channel c) c 0 0 clock.zeroInspect fs
    (.inspect 0 0 0 (((recorded.slice c).cfg 0 0).mask 0 0))
  skip : Lift.ReaderOccurrence (v.channel c) c 0 0 clock.zeroSkip fs (.skip 0 0)
  second : Lift.ReaderOccurrence (v.channel c) c 0 7 clock.sevenInspect fs
    (.inspect 0 0 0 (((recorded.slice c).cfg 0 7).mask 0 0))
  copy : Lift.ReaderOccurrence (v.channel c) c 0 7 clock.sevenCopy fs
    (.copyToNvl 0 0 ((line (v.channel c) clock.sevenCopy).past.seven.tail%4))
  grant : Slot (c := c) (v.channel c) clock fs
  wait : Lift.ReaderOccurrence (v.channel c) c 0 7 clock.sevenWait fs (.fullWait 0 0)

theorem matched (h : Journey log v c x clock)
    (path : Lift.Coupled (v.channel c) c 0 log.cut t fs) : Matched log v c x clock fs := by
  have a := align h.source path (q := 0) (by decide) rfl
  have bound := h.source.aligned
  have early := h.zero.path.clocks
  have hit := h.seven.path.clocks
  have steps := h.hit
  exact ⟨h,a,paired h a,path.reader (by omega) h.zero.path.inspect.2.2,
    path.reader (by omega) h.miss.2.2,path.reader (by omega) h.seven.path.inspect.2.2,
    path.reader (by omega) h.nvl.2.2,path.copy (by omega) h.nvl.2.2,
    path.reader (by omega) steps.2.2.2.2.2⟩

#assert_proof_axioms matched
end Q1.Progress.Native.Joint.Mapping.Archive
