import EVRows
import EVDomain

/-! Pending copies on the original global clock.  A forwarder owns one
source ticket.  An acquired receiver interval can own several merged
positions.  Neither the word value nor a slot residue identifies a visit. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F Use)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join WireLog
open N9.ForwarderBatch (Batch)
set_option maxRecDepth 65536
set_option maxHeartbeats 35000000

variable {B : Launch} {v : Pair.Trace B} {m k i j q : Nat} {c d : D} {r : R} {s : S}

def ForwardDue (w : CutView) (c d : D) (r : R) (s : S) (q : Nat) : Prop :=
  ∃ b, w.forwardCopy c d r = some b ∧ b.source = s ∧ b.ordinal = q

def ReceiverDue (w : CutView) (c d : D) (r : R) (j : Nat) : Prop :=
  ((w.counters c).port d r).done ≤ j ∧
    ∃ count, w.receiverCopy c d r = some count ∧ j < count

/-- Read the concrete batch without referring to the private projection helper. -/
theorem batchPhase (v : Pair.Trace B) (k : Nat) (c d : D) (r : R) (b : Batch) :
    (cutAt v k).forwardCopy c d r = some b ↔
      ((v.channel c).owner d r k).phase = .waitCopy b := by
  change _ = some b ↔ ((v.state k c).endp d r).owner.phase = .waitCopy b
  simp only [cutAt, cutView]
  generalize (v.state k c).endp d r = ep
  rcases ep with ⟨⟨phase,rem,h,t,p,n1,n2,n3,b0,flag⟩,win,post0,copy0⟩
  cases phase with
  | waitCopy a =>
    change some a = some b ↔ N9.ForwarderBatch.Phase.waitCopy a = .waitCopy b
    simp
  | _ =>
    change (none : Option Batch) = some b ↔ _
    constructor <;> intro eq <;> contradiction

theorem forwardCounters (due : ForwardDue (cutAt v k) c d r s q) :
    Output.closed (v.channel c) d r s k = q ∧
      Output.chose (v.channel c) d r s k = q+1 ∧
      (CreditBridge.atRow (v.channel c) d s r k).phase = .pending := by
  obtain ⟨b,hit,rfl,rfl⟩ := due
  have ph := (batchPhase v k c d r b).mp hit
  change (ForwardCredit.view b.source ((v.channel c).owner d r k)).safe = _ ∧
    (ForwardCredit.view b.source ((v.channel c).owner d r k)).copied = _ ∧
    (ForwardCredit.view b.source ((v.channel c).owner d r k)).phase = _
  simp [ForwardCredit.view,ForwardCredit.View.copied,ph]

private theorem crossed {f : Nat → Nat} (mono : Output.Increasing f)
    (edge : Extra.Fifo.Cross f i q) (k : Nat) : q < f k ↔ i < k :=
  ⟨Output.crosses mono edge,fun lt => Nat.lt_of_lt_of_le edge.2 (mono (i+1) k lt)⟩

/-- A second receive cannot silently replace an outstanding count. -/
private theorem keepCount {a : Q1.Progress.Input} {d : D} {r : R}
    (x : Q1.Progress.Endpoint) (pub : S → Nat) (op : PortOp) {count : Nat}
    (active : x.copying = some count) :
    (x.tick a d r pub op).copying = some count ∨
      count ≤ (x.tick a d r pub op).window.done := by
  cases op with
  | rest => exact .inl active
  | run | waitCopy =>
    left
    simp only [Q1.Progress.Endpoint.tick]
    split <;> exact active
  | receive =>
    left
    simp [Q1.Progress.Endpoint.tick,active]
  | finishRead =>
    right
    simp only [Q1.Progress.Endpoint.tick,active,N9.Batching.pull]
    split <;> exact Nat.le_refl _

theorem pendingPersists {a : Q1.Progress.Input} {w : Q1.Progress.Run a} {count : Nat}
    (active : Output.pending w d r k = some count) (le : k ≤ i) :
    Output.pending w d r i = some count ∨ count ≤ Output.taken w d r i := by
  induction le with
  | refl => exact .inl active
  | @step i _ ih =>
    rcases ih with hold | finished
    · unfold Output.pending Output.taken
      rw [Output.tick]
      exact keepCount _ _ _ hold
    · exact .inr (Nat.le_trans finished (Output.takenMono w d r i (i+1) (Nat.le_succ _)))

section Clock
variable (x : Visit v d m)
local notation "ch" => x.row.item.point.channel
local notation "rank0" => x.row.r
local notation "idx" => x.row.item.point.index
local notation "src" => x.row.item.source
local notation "ticket0" => x.row.item.ticket
local notation "route0" => v.channel ch
local notation "portAt" k => Q1.Progress.Cut.port (CutView.counters (cutAt v k) ch) d rank0

theorem forwardInterval (k : Nat) :
    ForwardDue (cutAt v k) ch d rank0 src ticket0 ↔
      x.clock.copy < k ∧ k ≤ x.clock.wait := by
  have path := x.line.path
  constructor
  · intro due
    obtain ⟨safe,chosen,_⟩ := forwardCounters due
    have inc := Output.monotone route0 d rank0 src
    refine ⟨(crossed inc.2.1 path.copy.input k).mp (by rw [chosen]; exact Nat.lt_succ_self _),?_⟩
    exact Nat.le_of_not_lt fun lt =>
      (Nat.ne_of_lt ((crossed inc.2.2 path.waitCross k).mpr lt)) safe.symm
  rintro ⟨lo,hi⟩
  obtain ⟨b,ph,source,ord⟩ := CreditBridge.Lift.NativeUse.phaseAt path.copy.event
  have same := (CreditBridge.Lift.NativeUse.heldUntil path.copy.event path.wait lo hi).1
  exact ⟨b,(batchPhase v k ch d rank0 b).mpr (by rw [same]; exact ph),source,ord⟩

theorem receiverInterval (k : Nat) :
    ReceiverDue (cutAt v k) ch d rank0 idx ↔
      x.clock.read < k ∧ k ≤ x.clock.finish := by
  have path := x.line.path
  change (Output.taken route0 d rank0 k ≤ idx ∧
    ∃ count, Output.pending route0 d rank0 k = some count ∧ idx < count) ↔ _
  constructor
  · rintro ⟨low,count,active,high⟩
    constructor
    · apply Nat.lt_of_not_ge
      intro early
      rcases pendingPersists active early with hold | finished
      · rw [path.receive.free] at hold
        contradiction
      · exact Nat.not_lt_of_ge (Nat.le_trans finished path.interval.1) high
    · exact Nat.le_of_not_lt fun lt => Nat.not_lt_of_ge low
        ((crossed (Output.takenMono route0 d rank0) path.finish k).mpr lt)
  rintro ⟨lo,hi⟩
  obtain ⟨active,same⟩ := path.held k lo hi
  exact ⟨Nat.le_trans (Nat.le_of_eq same) path.interval.1,_,active,path.finish.2⟩

theorem portDates (k : Nat) :
    (idx < (cutAt v k).nvlLocalTail ch d rank0 ↔ x.clock.copy < k) ∧
    (idx < (portAt k).tail ↔ x.clock.publish < k) ∧
    (idx < (portAt k).done ↔ x.clock.finish < k) := by
  have path := x.line.path
  refine ⟨crossed (Output.issuedMono route0 d rank0) path.copy.output k,?_,
    crossed (Output.takenMono route0 d rank0) path.finish k⟩
  have eq : (portAt k).tail = Output.posted route0 d rank0 k :=
    (((route0).sound k).endp d rank0).equal
  rw [eq]
  exact crossed (Output.postedMono route0 d rank0) path.publish k

theorem reservedUntil (lo : x.clock.copy < k) (hi : k ≤ x.clock.finish) :
    (cutAt v k).NvlReserved ch d rank0 idx ∧
    ¬ (cutAt v k).NvlUnreclaimed ch d rank0 idx := by
  have ring := N9.Batching.reachable ((B.slice ch).policy_valid d rank0)
    (((route0).sound k).endp d rank0).ring
  have notYet : ¬ idx < (portAt k).done :=
    fun lt => Nat.not_lt_of_ge hi (((portDates x k).2.2).mp lt)
  exact ⟨⟨Nat.le_trans ring.returned (Nat.le_of_not_lt notYet),(portDates x k).1.mpr lo⟩,
    fun bad => notYet bad.2⟩

theorem forwardDuty (due : ForwardDue (cutAt v k) ch d rank0 src ticket0) :
    (v.state k ch).waiting (B.slice ch) (.waitCopy d rank0) ∧
    (cutAt v k).nvlLocalTail ch d rank0 = idx+1 ∧ (portAt k).tail ≤ idx ∧
    (cutAt v k).NvlReserved ch d rank0 idx ∧
    (route0).owner d rank0 k = (route0).owner d rank0 (x.clock.copy+1) ∧
    (k < x.clock.wait → (route0).event d rank0 k = none) := by
  obtain ⟨lo,hi⟩ := (forwardInterval x k).mp due
  have path := x.line.path
  have freeze := CreditBridge.Lift.NativeUse.heldUntil path.copy.event path.wait lo hi
  have order := path.order
  refine ⟨(forwardCopy_waiting_iff v k ch d rank0).mp ?_,?_,?_,
    (reservedUntil x lo (by omega)).1,freeze⟩
  · obtain ⟨b,hit,_⟩ := due
    rw [hit]
    rfl
  · change Output.issued route0 d rank0 k = _
    have same : Output.issued route0 d rank0 k =
        Output.issued route0 d rank0 (x.clock.copy+1) :=
      congrArg N9.ForwarderBatch.State.nvlTail freeze.1
    rw [same,(Output.copyStep path.copy.event).2.2.2.2.2.2,path.copy.index]
  · exact Nat.le_of_not_lt fun lt =>
      (Nat.not_lt_of_ge (show k ≤ x.clock.publish by omega)) ((portDates x k).2.1.mp lt)

def receiptEnd := Output.taken route0 d rank0 (x.clock.finish+1)

theorem receiverDuty (due : ReceiverDue (cutAt v k) ch d rank0 idx) :
    (v.state k ch).waiting (B.slice ch) (.finishRead d rank0) ∧
    (cutAt v k).receiverCopy ch d rank0 = some (receiptEnd x) ∧
    (portAt k).done = (portAt x.clock.read).done ∧
    (portAt k).done ≤ idx ∧ idx < receiptEnd x ∧ receiptEnd x ≤ (portAt k).tail ∧
    (cutAt v k).NvlReserved ch d rank0 idx := by
  obtain ⟨lo,hi⟩ := (receiverInterval x k).mp due
  obtain ⟨hold,same⟩ := x.line.path.held k lo hi
  have eq : (cutAt v k).receiverCopy ch d rank0 = some (receiptEnd x) := hold
  have order := x.line.path.order
  refine ⟨?_,eq,same,due.1,x.line.path.finish.2,
    (receiverCopy_bounds v k ch d rank0 _ eq).2,(reservedUntil x (by omega) hi).1⟩
  change ((cutAt v k).receiverCopy ch d rank0).isSome = true
  rw [eq]
  rfl

theorem chosenSite {site : Site} (atSite : (v.channel c).site i = site)
    (real : site ≠ .idle) :
    (stepView v i).channel = c ∧ (stepView v i).site = site := by
  have actual := Native.Joint.chosen atSite real
  exact ⟨actual.select,(congrArg Attempt.site actual.action).trans atSite⟩

theorem waitSites :
    ((stepView v x.clock.wait).channel = ch ∧
      (stepView v x.clock.wait).site = .waitCopy d rank0) ∧
    ((stepView v x.clock.read).channel = ch ∧
      (stepView v x.clock.read).site = .receive d rank0) ∧
    ((stepView v x.clock.finish).channel = ch ∧
      (stepView v x.clock.finish).site = .finishRead d rank0) ∧
    (cutAt v x.clock.read).receiverCopy ch d rank0 = none ∧
    (cutAt v (x.clock.finish+1)).receiverCopy ch d rank0 = none := by
  have path := x.line.path
  exact ⟨chosenSite (CreditBridge.waitAt route0 d src rank0 path.wait) (by intro bad; contradiction),
    chosenSite path.receive.site (by intro bad; contradiction),
    chosenSite path.finishSite (by intro bad; contradiction),path.receive.free,path.cleared⟩

private theorem onWire {w : Word} {l : L} {n : Nat}
    (actual : Native.Joint.Chosen v c i)
    (ask : Q1.Progress.Evening.AtRead (v.channel c) i w l)
    (num : (v.channel c).values i w l = n) :
    (stepView v i).read B l = some (w,n) := by
  apply (StepView.read_iff _ _ _ _ _).mpr
  change (v.state i (v.offer i).channel).asks (B.slice (v.offer i).channel) l
      (v.offer i).offer.site = some w ∧
    (v.state i (v.offer i).channel).values (B.slice (v.offer i).channel) (v.offer i).offer w l = n
  rw [actual.select,actual.action]
  exact ⟨ask,num⟩

/-- The actual read count has a unique first cut.  The associated publication
can cover a later position than this row, hence the non-strict lower bound. -/
def Acquired : Prop :=
  (stepView v x.clock.read).read B 0 = some (.nvlTail d rank0,receiptEnd x) ∧
  (portAt x.clock.read).done ≤ idx ∧ idx < receiptEnd x ∧
  receiptEnd x ≤ (portAt x.clock.read).tail ∧
  (portAt x.clock.read).tail ≤ (portAt x.clock.read).done + 4 ∧
  ∃ t, x.clock.publish ≤ t ∧ t < x.clock.read ∧
    (stepView v t).channel = ch ∧
    (route0).event d rank0 t = some (.publishNvl (receiptEnd x)) ∧
    (portAt (t+1)).tail = receiptEnd x ∧
    (∀ k, receiptEnd x ≤ (portAt k).tail ↔ t < k) ∧
    Q1.Progress.Evening.Birth route0 x.clock.read (.nvlTail d rank0) 0 (t+1) ∧
    (∀ k, Q1.Progress.Evening.Birth route0 x.clock.read (.nvlTail d rank0) 0 k → k = t+1)

theorem acquired (h : Provider v m) : Acquired x := by
  have path := x.line.path
  have order := x.line.ordered
  have ring := N9.Batching.reachable ((B.slice ch).policy_valid d rank0)
    (((route0).sound x.clock.read).endp d rank0).ring
  have tail (k : Nat) : (portAt k).tail = Output.posted route0 d rank0 k :=
    (((route0).sound k).endp d rank0).equal
  have bounds := path.interval
  have fits : receiptEnd x ≤ (portAt x.clock.read).tail := by
    rw [tail]
    exact bounds.2.2.1
  have room : (((route0).state x.clock.read).ports d rank0).done < (B.slice ch).rows d rank0 :=
    Nat.lt_of_lt_of_le path.receive.before (Nat.le_trans fits ring.sent)
  have free : (((route0).state x.clock.read).endp d rank0).copying = none := path.receive.free
  have ask : Q1.Progress.Evening.AtRead route0 x.clock.read (.nvlTail d rank0) 0 := by
    unfold Q1.Progress.Evening.AtRead
    rw [path.receive.site]
    simp [World.asks,free,room]
  obtain ⟨j,birth,unique,wrote⟩ := h.words.lookup (show x.clock.read < m by omega) ask
  have value : (portAt j).tail = (route0).values x.clock.read (.nvlTail d rank0) 0 := birth.value
  have le : (route0).values x.clock.read (.nvlTail d rank0) 0 ≤
      Output.posted route0 d rank0 x.clock.read := by
    rw [← value,tail]
    exact Output.postedMono route0 d rank0 j x.clock.read birth.earlier
  have num : (route0).values x.clock.read (.nvlTail d rank0) 0 = receiptEnd x :=
    ((path.receive.value).trans (Nat.min_eq_left le)).symm
  have atJ := value.trans num
  have above : x.clock.publish < j := (portDates x j).2.1.mp
    (Nat.lt_of_lt_of_eq bounds.2.1 atJ.symm)
  refine ⟨onWire (Native.Joint.chosen path.receive.site (by intro bad; contradiction)) ask num,
    bounds.1,bounds.2.1,fits,by rw [tail]; exact bounds.2.2.2,?_⟩
  rcases wrote with zero | ⟨t,eq,lt,chosen,earlier⟩
  · omega
  subst j
  have before : (portAt t).tail < receiptEnd x := Nat.lt_of_lt_of_eq earlier num
  have change0 : Output.posted route0 d rank0 t < Output.posted route0 d rank0 (t+1) := by
    rw [← tail,← tail,atJ]
    exact before
  obtain ⟨release,_,same⟩ := Output.postedAt
    (show Extra.Fifo.Cross (Output.posted route0 d rank0) t
      (Output.posted route0 d rank0 t) from ⟨Nat.le_refl _,change0⟩)
  refine ⟨t,by omega,lt,chosen,?_,atJ,?_,birth,unique⟩
  · rw [release,← same,← tail,atJ]
  intro k
  constructor
  · intro reach
    apply Nat.lt_of_not_ge
    intro early
    have prior : (portAt k).tail ≤ (portAt t).tail := by
      rw [tail,tail]
      exact Output.postedMono route0 d rank0 k t early
    exact Nat.not_lt_of_ge (Nat.le_trans reach prior) before
  · intro later
    rw [← atJ,tail,tail]
    exact Output.postedMono route0 d rank0 (t+1) k later

end Clock

variable {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}

local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
open W2.Full (Op)

/-- Structural completion metadata.  There is no commit tick in this
descriptor and the optional effect payload does not supply a field value. -/
def CopyJob (z : Supplied u fit h done) (x : Visit v d m) : Prop :=
  let job := (z.source.w d).job x.row
  job.copy.ordinal = x.row.item.point.index ∧ job.copy.bytes = 1584 ∧
  job.copy.owner = 0 ∧ job.committed = true ∧
  job.covers 0 .read = true ∧ job.covers 0 .full = true ∧
  ∃ value, job.effects = .written value

private theorem writtenEffect {job : CommVerify.Completion.GroupCopy}
    (full : job.covers 0 .full = true) : ∃ value, job.effects = .written value := by
  simp only [CommVerify.Completion.GroupCopy.covers,Bool.and_eq_true] at full
  have effect := full.2
  cases e : job.effects with
  | written value => exact ⟨value,rfl⟩
  | pending | read =>
    simp [e,CommVerify.Completion.BulkEffect.done] at effect

theorem copyJob (g : Join.Recorded z p H Y) (x : Visit v d m) : CopyJob z x := by
  obtain ⟨ordinal,bytes,full,read0,_⟩ := (g.visits d x).job
  obtain ⟨owner,commit⟩ := (z.source.provider d).flight.issuer x.row
  exact ⟨ordinal,bytes,owner,commit,read0,full,writtenEffect full⟩

private theorem atEdge (g : Join.Recorded z p H Y) (x : Visit v d m)
    {a b : Op} (edge : Y.cause (node z p x a) (node z p x b)) : Join.Through z p Y x x a b := by
  refine ⟨edge,fun k => ?_⟩
  rw [← (g.visits d x).dates b k]
  exact ⟨fun hit => hit.2.1,fun live => ⟨g.past k _ _ edge live,live,edge⟩⟩

/-- Each link also has its exact gate in the restricted joined execution.
The private source release uses Capture.returns.  The separate put-to-drain
and publication path uses the full route of the given joined life. -/
def CopyLinks (z : Supplied u fit h done) (p : Posting v)
    (Y : Execution (Carrier z p) Nat) (x : Visit v d m) : Prop :=
  (∀ f, Join.Through z p Y x x (.load f) .drain ∧ Join.Through z p Y x x (.pull f) .drain) ∧
  ∀ a : Use, Join.Through z p Y x x (.pull a.field) (.put a) ∧
    Join.Through z p Y x x (.put a) .drain ∧ Join.Through z p Y x x .drain .publish ∧
    Join.Through z p Y x x .publish .consume ∧ Join.Through z p Y x x .consume (.slot a) ∧
    Join.Through z p Y x x (.slot a) .finish

theorem copyLinks (g : Join.Recorded z p H Y) (x : Visit v d m) : CopyLinks z p Y x := by
  constructor
  · intro f
    have capture := (z.source.provider d).flight
    have ret := (capture.returns x.row f (capture.waited x.row)).cause z.source.g.ok
    have released := (capture.released x.row f).cause z.source.g.ok
    exact ⟨atEdge g x ((g.actual.physical _ _).mpr released),
      atEdge g x ((g.actual.physical _ _).mpr ret)⟩
  intro a
  obtain ⟨_,_,_,_,_,deposit,full,announce,observe,begin0,end0⟩ :=
    (g.visits d x).route a.field a
  exact ⟨atEdge g x deposit,atEdge g x full,atEdge g x announce,atEdge g x observe,
    atEdge g x begin0,atEdge g x end0⟩

/-- Three concrete physical reads on the same Y.  A source word and its
private staging read exist at the copy tick.  A slot load is only observed
at finishRead.  The middle two links have distinct cut dates. -/
def CopyReads (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (x : Visit v d m) (k : Nat) : Prop :=
  let L := Live z p k
  let P := maskP (added z p (Join.guarded u h.cold p m) H) L
  let W := maskX Y L
  let N := node z p x
  let c := x.row.item.point.channel
  let r := x.row.r
  let j := x.row.item.point.index
  (∀ f, (EveningC.Read P W (N (.load f)) (N (.landing f)) (x.word u (.rdma f)) ↔
      x.clock.copy < k) ∧
    (EveningC.Read P W (N (.pull f)) (N (.fill f)) (x.word u (.rdma f)) ↔
      x.clock.copy < k) ∧
    (ForwardDue (cutAt v k) c d r x.row.item.source x.row.item.ticket ↔
      EveningC.Read P W (N (.pull f)) (N (.fill f)) (x.word u (.rdma f)) ∧
      ¬ W.cause (N (.pull f)) (N .drain))) ∧
  ∀ a : Use,
    (EveningC.Read P W (N (.slot a)) (N (.put a)) (x.word u (.rdma a.field)) ↔
      x.clock.finish < k) ∧
    (ReceiverDue (cutAt v k) c d r j ↔ W.cause (N .publish) (N .consume) ∧
      ¬ EveningC.Read P W (N (.slot a)) (N (.put a)) (x.word u (.rdma a.field))) ∧
    ((j < (cutAt v k).nvlLocalTail c d r ∧ (((cutAt v k).counters c).port d r).tail ≤ j) ↔
      L (N (.put a)) ∧ ¬ W.cause (N .drain) (N .publish))

theorem copyReads (g : Join.Recorded z p H Y) (x : Visit v d m) (k : Nat) :
    CopyReads z p H Y x k := by
  have life := g.visits d x
  have edges := copyLinks g x
  let L := Live z p k
  let P := maskP (added z p (Join.guarded u h.cold p m) H) L
  let W := maskX Y L
  let N := node z p x
  constructor
  · intro f
    have landed : EveningC.Read P W (N (.load f)) (N (.landing f)) (x.word u (.rdma f)) ↔
        x.clock.copy < k :=
      (Join.atDevice g.actual (readDevice x (.rdma f) z.source) k).trans (life.dates (.load f) k)
    have staged : EveningC.Read P W (N (.pull f)) (N (.fill f)) (x.word u (.rdma f)) ↔
        x.clock.copy < k :=
      (Join.atDevice g.actual (Channel.Port.physical ⟨d,x,.work f⟩ z.source).1 k).trans
        (life.dates (.pull f) k)
    have release : W.cause (N (.pull f)) (N .drain) ↔ x.clock.wait < k := (edges.1 f).2.2 k
    refine ⟨landed,staged,?_⟩
    exact (forwardInterval x k).trans
      (and_congr staged ((not_congr release).trans Nat.not_lt)).symm
  intro a
  have slot : EveningC.Read P W (N (.slot a)) (N (.put a)) (x.word u (.rdma a.field)) ↔
      x.clock.finish < k :=
    (Join.atDevice g.actual (readDevice x (.slot a) z.source) k).trans (life.dates (.slot a) k)
  obtain ⟨_,_,announce,observe,_,_⟩ := edges.2 a
  have read0 : W.cause (N .publish) (N .consume) ↔ x.clock.read < k := observe.2 k
  have post : W.cause (N .drain) (N .publish) ↔ x.clock.publish < k := announce.2 k
  have put : L (N (.put a)) ↔ x.clock.copy < k := life.dates (.put a) k
  refine ⟨slot,?_,?_⟩
  · have end0 : ¬ EveningC.Read P W (N (.slot a)) (N (.put a)) (x.word u (.rdma a.field)) ↔
        k ≤ x.clock.finish := (not_congr slot).trans Nat.not_lt
    exact (receiverInterval x k).trans (and_congr read0 end0).symm
  · have dates := portDates x k
    exact and_congr (dates.1.trans put.symm)
      (Nat.not_lt.symm.trans (not_congr (dates.2.1.trans post.symm)))

private theorem afterWait {a : Q1.Progress.Input} {w : Q1.Progress.Run a}
    (event : w.event d r i = some (.fullWait s q)) (b : Batch) :
    (w.owner d r (i+1)).phase ≠ .waitCopy b := by
  have step := w.emitted event
  generalize w.owner d r (i+1) = y at step ⊢
  generalize w.owner d r i = x at step
  cases step with
  | waited phase => intro eq; contradiction

private theorem waitingAt {site : Site}
    (chosen : (stepView v i).channel = c ∧ (stepView v i).site = site)
    (duty : (v.state i c).waiting (B.slice c) site) : (stepView v i).waiting B := by
  change (v.state i (stepView v i).channel).waiting (B.slice (stepView v i).channel)
    (stepView v i).site
  rw [chosen.1,chosen.2]
  exact duty

/-- Concrete endpoint witnesses, including a cut after fullWait when
the slot has been reserved but its tail is still private. -/
def CopyEndpoints (z : Supplied u fit h done) (p : Posting v) (x : Visit v d m) : Prop :=
  let c := x.row.item.point.channel
  let r := x.row.r
  let j := x.row.item.point.index
  let k := x.clock.wait+1
  let N := node z p x
  ForwardDue (cutAt v (x.clock.copy+1)) c d r x.row.item.source x.row.item.ticket ∧
  (stepView v x.clock.wait).channel = c ∧ (stepView v x.clock.wait).site = .waitCopy d r ∧
  (stepView v x.clock.wait).waiting B ∧ (cutAt v k).forwardCopy c d r = none ∧
  Live z p k (N .drain) ∧ ¬ Live z p k (N .publish) ∧
  (cutAt v k).NvlReserved c d r j ∧ (((cutAt v k).counters c).port d r).tail ≤ j ∧
  (stepView v x.clock.read).channel = c ∧ (stepView v x.clock.read).site = .receive d r ∧
  (cutAt v x.clock.read).receiverCopy c d r = none ∧
  ReceiverDue (cutAt v (x.clock.read+1)) c d r j ∧
  (stepView v x.clock.finish).channel = c ∧ (stepView v x.clock.finish).site = .finishRead d r ∧
  (stepView v x.clock.finish).waiting B ∧ (cutAt v (x.clock.finish+1)).receiverCopy c d r = none

theorem copyEndpoints (g : Join.Recorded z p H Y) (x : Visit v d m) : CopyEndpoints z p x := by
  have order := x.line.path.order
  have life := g.visits d x
  obtain ⟨wait0,start0,end0,free,cleared⟩ := waitSites x
  have w := (forwardInterval x x.clock.wait).mpr ⟨by omega,Nat.le_refl _⟩
  have e := (receiverInterval x x.clock.finish).mpr ⟨by omega,Nat.le_refl _⟩
  have later : ¬ Live z p (x.clock.wait+1) (node z p x .publish) := by
    intro live
    have lt : x.clock.publish < x.clock.wait+1 := (life.dates .publish _).mp live
    omega
  refine ⟨(forwardInterval x _).mpr ⟨Nat.lt_succ_self _,by omega⟩,wait0.1,wait0.2,
    waitingAt wait0 (forwardDuty x w).1,?_,(life.dates .drain _).mpr (Nat.lt_succ_self _),
    later,(reservedUntil x (k := x.clock.wait+1) (by omega) (by omega)).1,?_,
    start0.1,start0.2,free,(receiverInterval x _).mpr ⟨Nat.lt_succ_self _,by omega⟩,
    end0.1,end0.2,waitingAt end0 (receiverDuty x e).1,cleared⟩
  · cases hit : (cutAt v (x.clock.wait+1)).forwardCopy x.row.item.point.channel d x.row.r with
    | none => rfl
    | some b =>
      exact (afterWait x.line.path.wait b
        ((batchPhase v _ x.row.item.point.channel d x.row.r b).mp hit)).elim
  · exact Nat.le_of_not_lt fun lt => later
      ((life.dates .publish _).mpr ((portDates x _).2.1.mp lt))

def CopyDuties (x : Visit v d m) (k : Nat) : Prop :=
  let c := x.row.item.point.channel
  let r := x.row.r
  let j := x.row.item.point.index
  let port := ((cutAt v k).counters c).port d r
  (ForwardDue (cutAt v k) c d r x.row.item.source x.row.item.ticket →
    (v.state k c).waiting (B.slice c) (.waitCopy d r) ∧
    (cutAt v k).nvlLocalTail c d r = j+1 ∧ port.tail ≤ j ∧
    (cutAt v k).NvlReserved c d r j ∧
    (v.channel c).owner d r k = (v.channel c).owner d r (x.clock.copy+1) ∧
    (k < x.clock.wait → (v.channel c).event d r k = none)) ∧
  (ReceiverDue (cutAt v k) c d r j →
    (v.state k c).waiting (B.slice c) (.finishRead d r) ∧
    (cutAt v k).receiverCopy c d r = some (receiptEnd x) ∧
    port.done = (((cutAt v x.clock.read).counters c).port d r).done ∧
    port.done ≤ j ∧ j < receiptEnd x ∧ receiptEnd x ≤ port.tail ∧
    (cutAt v k).NvlReserved c d r j)

structure VisitWait (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (x : Visit v d m) : Prop where
  row : RowAt z p H Y x
  job : CopyJob z x
  links : CopyLinks z p Y x
  acquire : Acquired x
  endpoints : CopyEndpoints z p x
  reads : ∀ k, CopyReads z p H Y x k
  duties : ∀ k, CopyDuties x k
  forward : ∀ k, ForwardDue (cutAt v k) x.row.item.point.channel d x.row.r
    x.row.item.source x.row.item.ticket ↔ x.clock.copy < k ∧ k ≤ x.clock.wait
  receiver : ∀ k, ReceiverDue (cutAt v k) x.row.item.point.channel d x.row.r
    x.row.item.point.index ↔ x.clock.read < k ∧ k ≤ x.clock.finish
  dates : ∀ k,
    let c := x.row.item.point.channel
    let j := x.row.item.point.index
    let port := ((cutAt v k).counters c).port d x.row.r
    (j < (cutAt v k).nvlLocalTail c d x.row.r ↔ x.clock.copy < k) ∧
    (j < port.tail ↔ x.clock.publish < k) ∧ (j < port.done ↔ x.clock.finish < k)

theorem visitWait (fixed0 : OnGraph z) (g : Join.Recorded z p H Y) (x : Visit v d m) :
    VisitWait z p H Y x :=
  ⟨rowAt fixed0 g x,copyJob g x,copyLinks g x,acquired x h,copyEndpoints g x,
    copyReads g x,fun k => ⟨forwardDuty x (k := k),receiverDuty x (k := k)⟩,
    forwardInterval x,receiverInterval x,portDates x⟩

/-- The reverse lookup starts with the actual pending batch, even if the
querying cut was specified without a row or a bound by the terminal cut. -/
theorem forwardOwner (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (due : ForwardDue (cutAt v k) c d r s q) :
    ∃ x : Visit v d m, EveningC.Identifies x.row c s r q ∧ VisitWait z p H Y x ∧
      (x.clock.copy < k ∧ k ≤ x.clock.wait) ∧
      ∀ y : Visit v d m, EveningC.Identifies y.row c s r q → y = x := by
  obtain ⟨safe,chosen,phase⟩ := forwardCounters due
  have on := CreditBridge.pendingHit (v.channel c) d s r (congrFun h.cold c) k phase
  change ((B.slice c).cfg d r).routed s (Output.closed (v.channel c) d r s k) = true at on
  rw [safe] at on
  have limits := Output.limits (v.channel c) d r s k
  have range : q < (B.slice c).total d s :=
    Nat.le_trans (Nat.le_of_eq chosen.symm) (Nat.le_trans limits.2.1 limits.2.2)
  have take0 : EveningC.Taken v d m c s r q :=
    (EveningC.takenAtDone h.cold done.complete).mpr ⟨range,on⟩
  obtain ⟨x,id0⟩ := Join.visitOfTaken h.cold take0
  refine ⟨x,id0,visitWait fixed0 g x,(forwardInterval x k).mp ?_,
    fun y other => Join.visitOfIdentity other id0⟩
  rw [id0.channel,id0.reader,id0.sender,id0.absolute]
  exact due

/-- Every actual outstanding receiver position names exactly one visit.
A count can serve many positions without collapsing their identities. -/
theorem receiverOwner (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (due : ReceiverDue (cutAt v k) c d r j) :
    ∃ x : Visit v d m, x.row.r = r ∧ x.row.item.point = ⟨c,j⟩ ∧ VisitWait z p H Y x ∧
      (x.clock.read < k ∧ k ≤ x.clock.finish) ∧
      ∀ y : Visit v d m, y.row.r = r → y.row.item.point = ⟨c,j⟩ → y = x := by
  obtain ⟨count,active,lt⟩ := due.2
  have ring := N9.Batching.reachable ((B.slice c).policy_valid d r)
    (((v.channel c).sound k).endp d r).ring
  have range : j < (B.slice c).rows d r := Nat.lt_of_lt_of_le lt
    (Nat.le_trans (receiverCopy_bounds v k c d r count active).2 ring.sent)
  have final : Output.taken (v.channel c) d r m = (B.slice c).rows d r :=
    ((done.complete c).windows d r).2.1
  have pos : Output.Consumed v d r m ⟨c,j⟩ := Nat.lt_of_lt_of_eq range final.symm
  obtain ⟨item,a,point⟩ := Output.origin h.cold pos
  obtain ⟨clock,line⟩ := Output.line h.cold a
  let x : Visit v d m := ⟨⟨r,item,a⟩,clock,line⟩
  refine ⟨x,rfl,point,visitWait fixed0 g x,(receiverInterval x k).mp ?_,?_⟩
  · change ReceiverDue (cutAt v k) item.point.channel d r item.point.index
    rw [point]
    exact due
  intro y rank hit
  have same : y.row.item.point = x.row.item.point := hit.trans point.symm
  have eq : y.row = x.row :=
    Direct.sameEntry (congrArg Point.channel same) rank (congrArg Point.index same)
  exact sameVisit y x rank (.inr (congrArg (fun a : Direct.Row v d m =>
    a.item.row B d a.r) eq))

/-- No source ticket needs to be guessed by a scheduler seeing a blocked
forwarder.  Uniqueness here quantifies over every visit on that port. -/
theorem forwardWaiting (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (waiting : (v.state k c).waiting (B.slice c) (.waitCopy d r)) :
    ∃ x : Visit v d m, x.row.item.point.channel = c ∧ x.row.r = r ∧
      VisitWait z p H Y x ∧ (x.clock.copy < k ∧ k ≤ x.clock.wait) ∧
      ∀ y : Visit v d m, y.row.item.point.channel = c → y.row.r = r →
        y.clock.copy < k → k ≤ y.clock.wait → y = x := by
  have some0 := (forwardCopy_waiting_iff v k c d r).mpr waiting
  cases active : (cutAt v k).forwardCopy c d r with
  | none => simp [active] at some0
  | some b =>
    have due : ForwardDue (cutAt v k) c d r b.source b.ordinal := ⟨b,active,rfl,rfl⟩
    obtain ⟨x,id0,proof,window,unique⟩ := forwardOwner fixed0 g due
    refine ⟨x,id0.channel,id0.reader,proof,window,?_⟩
    intro y same rank lo hi
    have also := (forwardInterval y k).mpr ⟨lo,hi⟩
    rw [same,rank] at also
    obtain ⟨other,hit,src,ord⟩ := also
    have eq := Option.some.inj (hit.symm.trans active)
    subst other
    exact unique y ⟨same,src.symm,rank,ord.symm⟩

/-- A pending receiver always has at least the first not-yet-finished row. -/
theorem receiverWaiting (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (waiting : (v.state k c).waiting (B.slice c) (.finishRead d r)) :
    ∃ x : Visit v d m, x.row.r = r ∧
      x.row.item.point = ⟨c,(((cutAt v k).counters c).port d r).done⟩ ∧
      VisitWait z p H Y x ∧ (x.clock.read < k ∧ k ≤ x.clock.finish) ∧
      (cutAt v k).receiverCopy c d r = some (receiptEnd x) := by
  change ((cutAt v k).receiverCopy c d r).isSome = true at waiting
  obtain ⟨count,active⟩ : ∃ count, (cutAt v k).receiverCopy c d r = some count := by
    cases hit : (cutAt v k).receiverCopy c d r with
    | none => simp [hit] at waiting
    | some n => exact ⟨n,rfl⟩
  let j := (((cutAt v k).counters c).port d r).done
  have due : ReceiverDue (cutAt v k) c d r j :=
    ⟨Nat.le_refl _,count,active,(receiverCopy_bounds v k c d r count active).1⟩
  obtain ⟨x,rank,point,proof,window,_⟩ := receiverOwner fixed0 g due
  have hit := (receiverDuty x ((receiverInterval x k).mpr window)).2.1
  rw [point,rank] at hit
  exact ⟨x,rank,point,proof,window,hit⟩

/-- Overlapping reservations of the same receiver agree on one acquire
and one finish.  This relation does not identify distinct merged indices. -/
theorem sharedReceiver (x y : Visit v d m) (own : EveningC.Owner x.row y.row)
    (left : ReceiverDue (cutAt v k) x.row.item.point.channel d x.row.r x.row.item.point.index)
    (right : ReceiverDue (cutAt v k) y.row.item.point.channel d y.row.r y.row.item.point.index) :
    x.clock.read = y.clock.read ∧ x.clock.finish = y.clock.finish ∧ receiptEnd x = receiptEnd y := by
  obtain ⟨lx,hx⟩ := (receiverInterval x k).mp left
  obtain ⟨ly,hy⟩ := (receiverInterval y k).mp right
  have first := x.line.path
  have second := y.line.path
  have count := (receiverDuty x left).2.1
  rw [own.1,own.2] at first count
  refine ⟨?_,?_,Option.some.inj (count.symm.trans (receiverDuty y right).2.1)⟩
  · rcases Nat.lt_trichotomy x.clock.read y.clock.read with lt|eq|gt
    · have hit := (first.held y.clock.read lt (by omega)).1
      rw [second.receive.free] at hit
      contradiction
    · exact eq
    · have hit := (second.held x.clock.read gt (by omega)).1
      rw [first.receive.free] at hit
      contradiction
  rcases Nat.lt_trichotomy x.clock.finish y.clock.finish with lt|eq|gt
  · have hit := (second.held (x.clock.finish+1) (by omega) lt).1
    rw [first.cleared] at hit
    contradiction
  · exact eq
  · have hit := (first.held (y.clock.finish+1) (by omega) gt).1
    rw [second.cleared] at hit
    contradiction

#assert_proof_axioms batchPhase
#assert_proof_axioms forwardCounters
#assert_proof_axioms crossed
#assert_proof_axioms keepCount
#assert_proof_axioms pendingPersists
#assert_proof_axioms forwardInterval
#assert_proof_axioms receiverInterval
#assert_proof_axioms portDates
#assert_proof_axioms reservedUntil
#assert_proof_axioms forwardDuty
#assert_proof_axioms receiverDuty
#assert_proof_axioms chosenSite
#assert_proof_axioms waitSites
#assert_proof_axioms onWire
#assert_proof_axioms acquired
#assert_proof_axioms writtenEffect
#assert_proof_axioms copyJob
#assert_proof_axioms atEdge
#assert_proof_axioms copyLinks
#assert_proof_axioms copyReads
#assert_proof_axioms afterWait
#assert_proof_axioms waitingAt
#assert_proof_axioms copyEndpoints
#assert_proof_axioms visitWait
#assert_proof_axioms forwardOwner
#assert_proof_axioms receiverOwner
#assert_proof_axioms forwardWaiting
#assert_proof_axioms receiverWaiting
#assert_proof_axioms sharedReceiver
#print axioms visitWait
#print axioms forwardWaiting
#print axioms receiverWaiting
#print axioms sharedReceiver
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
