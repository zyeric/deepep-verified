import DispatchHandoff
import BatchExample

/-! Arbitrary 12-ticket streams can carry actual source bytes in the
serialized graph. Preserve addresses and RF, replace ONLY data values.
This is a satisfiability witness, not an observed GPU schedule. -/
namespace N9.Handoff.Witness
open CommVerify.EventGraph JointReceiver
open N9.ReceiverClosure N9.ReceiverClosure.Example N9.Reference N9.ReceiverLanes
open N9.Batching N9.Batching.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable (src : Source) (xs : List Image)

def bytes (q i : Nat) : Nat :=
  match xs[q]? with
  | none => 0
  | some img => encode src img i

def paint (z : Nat) :=
  if pos z < 576 then bytes src xs (gen z) (pos z) else value z

def graph : Graph := { program with writeValue := paint src xs }
def snapshot : Observation := { obs with readValue := fun r => paint src xs (rf r) }
def run : Run := { demo with value := fun q i => bytes src xs q i.val }

theorem legal : Consistent (graph src xs) (snapshot src xs) := by
  refine ⟨ok.rfIsWrite,ok.rfSameAddress,fun _ => rfl, ok.programOrderCausal,
    ok.directSyncCausal,ok.causeTrans,ok.causeIrrefl,ok.coherenceTyped,ok.coherenceTrans,
    ok.coherenceIrrefl,ok.coherenceTotal,ok.causalWritesCoherent,ok.initializationCoherent,?_⟩
  intro a b earlier com
  apply ok.noCommunicationCycle earlier
  cases com with
  | readsFrom r => exact .readsFrom r
  | fromRead r h => exact .fromRead r h

theorem geometry : Layout (graph src xs) (run src xs) := by
  refine ⟨layout.length,layout.index,?_,layout.identity,layout.reader,layout.owners⟩
  intro q issued i
  obtain ⟨write,init,addr,_⟩ := layout.writer q issued i
  refine ⟨write,init,addr,?_,?_⟩
  · change paint src xs (idAt q i.val) = bytes src xs q i.val
    have low : i.val < 20000 := by omega
    simp [paint,id_pos q low,id_gen q low,i.isLt]
  · change bytes src xs q i.val < 256
    unfold bytes
    split
    · decide
    · exact bounded _ _ _

theorem tail {q : Nat} {s : Nat} (w : program.access s = .write)
    (addr : program.address s = program.address ((ticket q).poll 0)) :
    (graph src xs).writeValue s = program.writeValue s := by
  obtain ⟨_,bound⟩ := (write_iff _).mp w
  change paint src xs s = value s
  rw [paint]
  apply ite_eq_right
  intro bad
  rw [(pollAt q 0).2] at addr
  simp [program,slot,key,bound,show pos s ≠ 576 by omega] at addr

theorem poll (q : Nat) (l : ReceiverLanes.Lane) :
    (snapshot src xs).readValue ((ticket q).poll l) = q+1 := by
  have hi : 577+l.val < 20000 := by omega
  simp [snapshot,paint,rf,ticket,source,id_pos q hi,id_gen q hi,
    show 577+l.val < 620 by omega, id_pos q (show 576 < 20000 by decide),
    value,id_gen q (show 576 < 20000 by decide)]

theorem controls (q : Nat) (used : q < 12) :
    Control (graph src xs) (snapshot src xs) (ticket q) := by
  have c := control q used
  exact ⟨c.head, by rw [poll]; exact Nat.lt_succ_self _, c.pollRead,c.same,c.acquire,c.scope,
    c.issue,c.metadata,c.post,c.topk,c.previous,c.next,c.data⟩

theorem paintedSend (a : Plan) :
    Send a serial (graph src xs) (snapshot src xs) (run src xs) Reference.Examples.ports := by
  have f := sender a
  refine ⟨legal src xs,geometry src xs,f.projects,controls src xs,f.member,f.sameBatch,
    f.committed,f.retireSource,f.reuseAfterFull,f.last,f.commits,f.waitRule,f.exportAt,
    ?_,?_,f.fence,f.toFence,f.toIssue,f.importAt⟩
  · intro q used s write addr
    rw [tail src xs (q:=q) write addr]
    exact f.boundary q used s write addr
  · intro q used s write addr
    rw [tail src xs (q:=q) write addr]
    exact f.release q used s write addr

def fixed := receiver endOnly (by unfold Policy.valid; decide) rfl

def paintedReceive :
    Receive endOnly serial (graph src xs) (snapshot src xs) (run src xs) Reference.Examples.ports where
  pre := fixed.pre
  lead := fixed.lead
  rendezvous := fixed.rendezvous
  endWarp := fixed.endWarp
  ordinary := fixed.ordinary
  tx := fixed.tx
  waitAt := fixed.waitAt
  phase := fixed.phase
  capture := fixed.capture
  success := fixed.success
  loop := fixed.loop
  head := fixed.head
  sample := fixed.sample
  legal := fixed.legal
  sameTail := fixed.sameTail
  selected := fixed.selected
  room := fixed.room
  ret := fixed.ret
  got := fixed.got
  leave := fixed.leave
  observed := fixed.observed
  release := fixed.release
  liftSync := fixed.liftSync
  enter := fixed.enter
  overwrite := fixed.overwrite

theorem connects :
    Chain endOnly serial (graph src xs) (snapshot src xs) (run src xs)
      Reference.Examples.ports (paintedReceive src xs) := by
  have c := linked endOnly (by unfold Policy.valid; decide) rfl
  exact ⟨c.count,c.branch,c.tailSync,c.localReturn,c.project⟩

def terminal (n : xs.length = 12) : Queue src xs where
  p := graph src xs
  x := snapshot src xs
  d := run src xs
  path := .reference (paintedSend src xs endOnly) (paintedReceive src xs)
    (fun _ => connects src xs) (by unfold Policy.valid; decide)
  issued := by change 12 ≤ xs.length; omega
  bind := by
    change Supplied src (run src xs) (xs.take 12)
    rw [List.take_of_length_le (by omega)]
    intro q img member b
    change bytes src xs q b.val = _
    simp [bytes,member]

theorem original : Realized (graph src xs) (snapshot src xs) (run src xs) := by
  have h := exampleRealized
  refine ⟨legal src xs, geometry src xs,h.credit,controls src xs,?_,?_,h.response,h.serialize⟩
  · intro q live
    have f := h.pub q live
    refine ⟨f.basic,f.law,f.registered,f.arrival,f.firstFlag,f.bridge,?_⟩
    intro s w addr gt
    rw [tail src xs (q:=q) w addr] at gt
    exact f.signals s w addr gt
  · intro q live
    have f := h.pull q live
    exact ⟨f.request,f.well,f.finish,f.serial⟩

def referenceChoice (strengthen : Bool) (n : xs.length = 12) : Queue src xs :=
  if strengthen then terminal src xs n else
  { terminal src xs n with
    path := .original (original src xs)
      (by
        intro q _ _ l _
        change q < (snapshot src xs).readValue ((ticket q).poll l)
        rw [poll]
        omega)
      (by intros; rfl) }

-- Intentionally issue domain one first. The placement must restore
-- domain zero before it, whatever the packet values.
def backwards (dst : Fin 2) (r : Fin 8) :=
  wanted dst r 1 ++ wanted dst r 0

theorem reversedPrefix (dst : Fin 2) (r : Fin 8) :
    SourcesPrefix (backwards dst r) (wanted dst r) := by
  intro s
  have same : fromSource s (backwards dst r) = wanted dst r s := by decide +revert
  rw [same]; exact List.prefix_refl _

theorem positive (dst : Fin 2) (r : Fin 8) (active : r = 0 ∨ r = 7)
    (strengthen : Bool) :
    ∃ q : Queue src (backwards dst r),
      q.d.used = 12 ∧
      (q.stores dst r).length = 12 ∧
      Queue.Result src dst r (fun pos => (q.stores dst r).reverse.lookup pos) := by
  have n : (backwards dst r).length = 12 := by
    clear strengthen
    revert active
    decide +revert
  let q := referenceChoice src (backwards dst r) strengthen n
  have done : q.d.used = 12 := by
    unfold q referenceChoice
    split <;> rfl
  have seen : Queue.Observed (fun pos => (q.stores dst r).reverse.lookup pos) (q.stores dst r) :=
    fun _ => rfl
  have count : (backwards dst r).length = (orderedOutput (wanted dst r)).length := by
    simp [backwards,orderedOutput,Nat.add_comm]
  have pref := reversedPrefix dst r
  exact ⟨q,done,(q.partialRows pref).1.trans done,
    (q.handoff pref count (done.trans n.symm) seen).2⟩

#assert_proof_axioms original
#assert_proof_axioms positive

#assert_proof_axioms legal
#assert_proof_axioms connects
end N9.Handoff.Witness
