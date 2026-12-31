import EVWireEdges
import EVPortBirth

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (AtRead Birth Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open Extra.Fifo (Cross)
open Pulse (Node)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D}

abbrev headAt (c d : D) (r : R) (tick : Nat) := Node.put c (.nvlHead d r) (tick+1)

abbrev returnedHead {a : Input} (w : Q1.Progress.Run a) (d : D) (r : R) (k : Nat) :=
  (Word.nvlHead d r).value (w.cut k)

private theorem headLeTaken {a : Input} (w : Q1.Progress.Run a) (d : D) (r : R) (k : Nat) :
    returnedHead w d r k ≤ taken w d r k :=
  (N9.Batching.reachable (a.policy_valid d r) ((w.sound k).endp d r).ring).returned

private theorem headNoFinish {a : Input} {d : D} {r : R} (x : Q1.Progress.Endpoint)
    (pub : S → Nat) (op : PortOp) (h : op ≠ .finishRead) :
    (x.tick a d r pub op).window.head = x.window.head := by
  cases op <;> simp [Q1.Progress.Endpoint.tick,Q1.Progress.Endpoint.go,Q1.Progress.Endpoint.write] at *
  all_goals split <;> simp [N9.Batching.push] <;> try split <;> rfl

private theorem headRise {a : Input} {w : Q1.Progress.Run a} {d : D} {r : R} {k : Nat}
    (rise : returnedHead w d r k < returnedHead w d r (k+1)) :
    w.site k = .finishRead d r ∧
    pending w d r k = some (returnedHead w d r (k+1)) ∧
    returnedHead w d r (k+1) = taken w d r (k+1) := by
  have op : (w.site k).port (w.values k) d r = .finishRead := by
    apply Classical.byContradiction
    intro ne
    have eq : returnedHead w d r (k+1) = returnedHead w d r k := by
      change ((w.state (k+1)).endp d r).window.head = ((w.state k).endp d r).window.head
      rw [Output.tick]
      exact headNoFinish _ _ _ ne
    exact Nat.ne_of_lt rise eq.symm
  have site : w.site k = .finishRead d r := by
    have e := op
    cases hs : w.site k <;> simp [hs,Site.port] at e
    all_goals (try split at e) <;> simp_all
  refine ⟨site,?_⟩
  change ((w.state k).endp d r).copying = some ((w.state (k+1)).endp d r).window.head ∧
    ((w.state (k+1)).endp d r).window.head = ((w.state (k+1)).endp d r).window.done
  change ((w.state k).endp d r).window.head < ((w.state (k+1)).endp d r).window.head at rise
  rw [Output.tick,op] at rise ⊢
  cases req : ((w.state k).endp d r).copying with
  | none => simp [Q1.Progress.Endpoint.tick,req] at rise
  | some m =>
    simp only [Q1.Progress.Endpoint.tick,req,N9.Batching.pull] at rise ⊢
    split at rise
    · rename_i notify
      simp [notify]
    · exact (Nat.lt_irrefl _ rise).elim

variable {x : Visit v d n}


/-- The unique returned-head version that first frees this row. Its actual
writer is a receiver finish on the same port, possibly for a later batch. -/
structure HeadPublication (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (x : Visit v d n) (tick : Nat) : Prop where
  edge : publish z p H (node z p x .finish)
    (headAt x.row.item.point.channel d x.row.r tick)
  crossed : Cross (returnedHead (v.channel x.row.item.point.channel) d x.row.r)
    tick x.row.item.point.index
  bounds : x.clock.finish ≤ tick ∧ tick < n
  site : (v.channel x.row.item.point.channel).site tick = .finishRead d x.row.r
  batch : pending (v.channel x.row.item.point.channel) d x.row.r tick =
      some (returnedHead (v.channel x.row.item.point.channel) d x.row.r (tick+1)) ∧
    returnedHead (v.channel x.row.item.point.channel) d x.row.r (tick+1) =
      taken (v.channel x.row.item.point.channel) d x.row.r (tick+1)
  uniqueTick : ∀ k,
    Cross (returnedHead (v.channel x.row.item.point.channel) d x.row.r)
      k x.row.item.point.index → k = tick

theorem headPublicationOfCross (life : Life z p H Y x) {tick : Nat} (lt : tick < n)
    (cross : Cross (returnedHead (v.channel x.row.item.point.channel) d x.row.r) tick x.row.item.point.index) : HeadPublication z p H x tick := by
  have rise : (returnedHead (v.channel x.row.item.point.channel) d x.row.r) tick < (returnedHead (v.channel x.row.item.point.channel) d x.row.r) (tick+1) := Nat.lt_of_le_of_lt cross.1 cross.2
  have takenAtTick : x.row.item.point.index < taken (v.channel x.row.item.point.channel) d x.row.r (tick+1) :=
    Nat.lt_of_lt_of_le cross.2 (headLeTaken (v.channel x.row.item.point.channel) d x.row.r (tick+1))
  have finish : x.clock.finish ≤ tick :=
    Nat.le_of_lt_succ (crosses (takenMono (v.channel x.row.item.point.channel) d x.row.r) x.line.path.finish takenAtTick)
  have edge : publish z p H (node z p x .finish)
      (headAt x.row.item.point.channel d x.row.r tick) :=
    ⟨Pulse.signal_iff.mpr ⟨lt,rise⟩,
      (life.dates .finish (tick+1)).mpr (Nat.lt_succ_of_le finish), .head x cross.2⟩
  obtain ⟨site,active,value⟩ := headRise rise
  have mono (i j) (le : i ≤ j) : (returnedHead (v.channel x.row.item.point.channel) d x.row.r) i ≤ (returnedHead (v.channel x.row.item.point.channel) d x.row.r) j :=
    Evening.monotone (v.channel x.row.item.point.channel) (Word.nvlHead d x.row.r) le
  exact ⟨edge,cross,⟨finish,lt⟩,site,⟨active,value⟩,
    fun _ other => Extra.Fifo.once mono other cross⟩

theorem onHead (g : Recorded z p H Y) (x : Visit v d n) :
    ∃ tick, HeadPublication z p H x tick := by
  have cold := Native.coldChannel v h.cold x.row.item.point.channel
  have zero : (returnedHead (v.channel x.row.item.point.channel) d x.row.r) 0 = 0 := by rw [returnedHead,Q1.Progress.Run.cut,cold]; rfl
  have takenEnd : taken (v.channel x.row.item.point.channel) d x.row.r n = (B.slice x.row.item.point.channel).rows d x.row.r :=
    ((done.complete x.row.item.point.channel).windows d x.row.r).2.1
  have headEnd : (returnedHead (v.channel x.row.item.point.channel) d x.row.r) n = (B.slice x.row.item.point.channel).rows d x.row.r :=
    ((done.complete x.row.item.point.channel).windows d x.row.r).2.2
  have high : x.row.item.point.index < (returnedHead (v.channel x.row.item.point.channel) d x.row.r) n :=
    Nat.lt_of_lt_of_eq (x.line.path.included x.line.ended) (takenEnd.trans headEnd.symm)
  obtain ⟨tick,lt,cross⟩ := Extra.Fifo.find zero high
  exact ⟨tick,headPublicationOfCross (g.visits d x) lt cross⟩

theorem HeadPublication.atFinish_iff {tick : Nat} (pub : HeadPublication z p H x tick) :
    tick = x.clock.finish ↔ x.row.item.point.index < (returnedHead (v.channel x.row.item.point.channel) d x.row.r) (x.clock.finish+1) := by
  constructor
  · rintro rfl
    exact pub.crossed.2
  · intro room
    exact (pub.uniqueTick _
      ⟨Nat.le_trans (headLeTaken (v.channel x.row.item.point.channel) d x.row.r _) x.line.path.finish.1,room⟩).symm

/-- With the source threshold of one, every positive finish advertises its
batch at the immediately following cut. -/
theorem onHeadAtFinish (g : Recorded z p H Y) (x : Visit v d n) (lag : B.nvlLag = 0) :
    HeadPublication z p H x x.clock.finish := by
  have eq (k : Nat) : (returnedHead (v.channel x.row.item.point.channel) d x.row.r) k = taken (v.channel x.row.item.point.channel) d x.row.r k :=
    World.sourceHead ((v.channel x.row.item.point.channel).reached k) d x.row.r lag
  apply headPublicationOfCross (g.visits d x) x.line.ended
  exact ⟨Nat.le_trans (Nat.le_of_eq (eq _)) x.line.path.finish.1,
    Nat.lt_of_lt_of_eq x.line.path.finish.2 (eq _).symm⟩

private theorem cachePreserved {cfg : N9.ForwarderBatch.Inputs} {x y : N9.ForwarderBatch.State}
    {e : N9.ForwarderBatch.Event} (step : N9.ForwarderBatch.Step cfg x e y)
    (skip : ∀ m, e ≠ .readNvlHead m) : y.nvlHead = x.nvlHead := by
  cases step <;> first | rfl | exact (skip _ rfl).elim

private theorem sampleFields {cfg : N9.ForwarderBatch.Inputs}
    {x y : N9.ForwarderBatch.State} {m : Nat}
    (step : N9.ForwarderBatch.Step cfg x (.readNvlHead m) y) :
    y.nvlHead = m ∧ x.phase = .nvlRoom ∧ ¬ x.hasNvlRoom cfg := by
  cases step with
  | readNvlHead phase blocked _ => exact ⟨rfl,phase,blocked⟩

private theorem cacheSample {a : Input} {w : Q1.Progress.Run a} {r : R} {read m : Nat}
    (hit : w.event d r read = some (.readNvlHead m)) :
    (w.owner d r (read+1)).nvlHead = m := by
  exact (sampleFields (w.emitted hit)).1

private theorem lastHeadSample {a : Input} {w : Q1.Progress.Run a} {r : R}
    (cold : w.state 0 = World.initial a) {copy : Nat}
    (pos : 0 < (w.owner d r copy).nvlHead) :
    ∃ read, read < copy ∧
      w.event d r read = some (.readNvlHead (w.owner d r copy).nvlHead) ∧
      ∀ k m, read < k → k < copy → w.event d r k ≠ some (.readNvlHead m) := by
  induction copy with
  | zero =>
    rw [Q1.Progress.Run.owner,cold] at pos
    simp [World.initial,Q1.Progress.Endpoint.start,N9.ForwarderBatch.initial] at pos
  | succ k ih =>
    by_cases last : ∃ m, w.event d r k = some (.readNvlHead m)
    · obtain ⟨m,hit⟩ := last
      have eq := cacheSample hit
      exact ⟨k,Nat.lt_succ_self _,by rw [eq,hit],fun _ _ lo hi => by omega⟩
    have same : (w.owner d r (k+1)).nvlHead = (w.owner d r k).nvlHead := by
      cases hit : w.event d r k with
      | none => exact congrArg N9.ForwarderBatch.State.nvlHead (w.ignored hit)
      | some ev =>
        exact cachePreserved (w.emitted hit) (fun m eq => last ⟨m,eq ▸ hit⟩)
    obtain ⟨read,lt,hit,absent⟩ := ih (same ▸ pos)
    refine ⟨read,by omega,by rw [same]; exact hit,?_⟩
    intro j m lo hi request
    by_cases eq : j = k
    · exact last ⟨m,eq ▸ request⟩
    · exact absent j m lo (by omega) request

private theorem rawHeadSample {a : Input} {w : Q1.Progress.Run a} {r : R} {read m : Nat}
    (hit : w.event d r read = some (.readNvlHead m)) :
    AtRead w read (.nvlHead d r) 0 ∧ m = w.values read (.nvlHead d r) 0 := by
  have guard : (w.owner d r read).phase = .nvlRoom ∧
      ¬ (w.owner d r read).hasNvlRoom (a.cfg d r) := by
    exact (sampleFields (w.emitted hit)).2
  have q : Extra.Poll.Query a d r (w.owner d r read) (.nvlHead d r) 0 :=
    .inl ⟨guard.1,guard.2,rfl,rfl⟩
  obtain ⟨atOwner,live⟩ := (w.logged d r read).mp (by rw [hit]; rfl)
  have site := atOwner.trans (Extra.Poll.atRun q)
  have ask : AtRead w read (.nvlHead d r) 0 := by
    unfold AtRead
    rw [site]
    exact (Extra.Poll.asks _).mpr q
  have valueLe : w.values read (.nvlHead d r) 0 ≤ returnedHead w d r read := by
    have ask0 : (w.state read).asks a 0 (w.offer read).site = some (.nvlHead d r) := ask
    have offerSite : (w.offer read).site = .run d r := site
    unfold Q1.Progress.Run.values World.values
    rw [ite_eq_left ask0,offerSite]
    exact Nat.min_le_right _ _
  have phase := guard.1
  have blocked := guard.2
  unfold Q1.Progress.Run.owner at phase blocked live
  have eq : min (w.values read (.nvlHead d r) 0) (returnedHead w d r read) = m := by
    simpa [Q1.Progress.Run.event,site,Site.port,Q1.Progress.Endpoint.event,Q1.Progress.Endpoint.action,Forward.waiting,
      Forward.action,phase,blocked,live,returnedHead,Word.value,Q1.Progress.Run.cut,World.cut,
      World.ports,Q1.Progress.Endpoint.port] using hit
  exact ⟨ask,eq.symm.trans (Nat.min_eq_left valueLe)⟩

abbrev headAskAt (c d : D) (r : R) (read : Nat) := Node.get c (.nvlHead d r) read 0

/-- The last request before a wrapping copy filled the actual used cache.
Its returned version can be later than the first version freeing this row. -/
structure HeadReuse (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (x : Visit v d n) (copy write read : Nat) : Prop where
  bounds : x.clock.finish ≤ write ∧ write < read ∧ read < copy
  publication : publish z p H (node z p x .finish)
    (headAt x.row.item.point.channel d x.row.r write)
  site : (v.channel x.row.item.point.channel).site write = .finishRead d x.row.r
  request : Pulse.Reads v n (headAskAt x.row.item.point.channel d x.row.r read)
  birth : Birth (v.channel x.row.item.point.channel) read (.nvlHead d x.row.r) 0 (write+1)
  source : Pulse.source v (headAskAt x.row.item.point.channel d x.row.r read) =
    headAt x.row.item.point.channel d x.row.r write
  cached : let w := v.channel x.row.item.point.channel
    (w.owner d x.row.r copy).nvlHead = w.values read (.nvlHead d x.row.r) 0
  room : x.row.item.point.index <
    Pulse.number v (headAskAt x.row.item.point.channel d x.row.r read)
  log : let w := v.channel x.row.item.point.channel
    w.event d x.row.r read = some (.readNvlHead (w.owner d x.row.r copy).nvlHead)
  last : ∀ k m, read < k → k < copy →
    (v.channel x.row.item.point.channel).event d x.row.r k ≠ some (.readNvlHead m)

theorem onHeadReuse (g : Recorded z p H Y) (x : Visit v d n)
    {s : S} {ticket index copy : Nat} (next : Copy (v.channel x.row.item.point.channel) d x.row.r s ticket index copy)
    (later : x.row.item.point.index < index) (slot : x.row.item.point.index % 4 = index % 4)
    (inTrace : copy ≤ n) :
    ∃ write read, HeadReuse z p H x copy write read := by
  have enough := (x.line.path.reuse next later slot).2.1
  have cold := Native.coldChannel v h.cold x.row.item.point.channel
  obtain ⟨read,lt,log,last⟩ := lastHeadSample cold (Nat.lt_of_le_of_lt (Nat.zero_le _) enough)
  obtain ⟨request,cached⟩ := rawHeadSample log
  have readLt := Nat.lt_of_lt_of_le lt inTrace
  have room : x.row.item.point.index < ((v.channel x.row.item.point.channel)).values read (Word.nvlHead d x.row.r) 0 :=
    Nat.lt_of_lt_of_eq enough cached
  obtain ⟨j,birth⟩ := (h.words _ _ readLt _ _ request).birth
  cases j with
  | zero =>
    have zero : (returnedHead (v.channel x.row.item.point.channel) d x.row.r) 0 = 0 := by rw [returnedHead,Q1.Progress.Run.cut,cold]; rfl
    exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq room (birth.value.symm.trans zero))).elim
  | succ write =>
    obtain ⟨prior,_,rise⟩ := birth.writer
    have covered : x.row.item.point.index < (returnedHead (v.channel x.row.item.point.channel) d x.row.r) (write+1) := Nat.lt_of_lt_of_eq room birth.value.symm
    have finished : x.clock.finish ≤ write :=
      Nat.le_of_lt_succ (crosses (takenMono (v.channel x.row.item.point.channel) d x.row.r) x.line.path.finish
        (Nat.lt_of_lt_of_le covered (headLeTaken (v.channel x.row.item.point.channel) d x.row.r _)))
    have out : publish z p H (node z p x .finish)
        (headAt x.row.item.point.channel d x.row.r write) :=
      ⟨Pulse.signal_iff.mpr ⟨Nat.lt_trans prior readLt,rise⟩,
        ((g.visits d x).dates .finish (write+1)).mpr (Nat.lt_succ_of_le finished),
        .head x covered⟩
    exact ⟨write,read,⟨⟨finished,prior,lt⟩,out,(headRise rise).1,⟨readLt,request⟩,birth,
      Pulse.source_iff.mpr birth,cached,room,log,last⟩⟩

#assert_proof_axioms headPublicationOfCross
#assert_proof_axioms onHead
#assert_proof_axioms HeadPublication.atFinish_iff
#assert_proof_axioms onHeadAtFinish
#assert_proof_axioms onHeadReuse
#print axioms onHead
#print axioms onHeadAtFinish
#print axioms onHeadReuse
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
