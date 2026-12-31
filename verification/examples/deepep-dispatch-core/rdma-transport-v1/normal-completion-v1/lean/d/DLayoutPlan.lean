import O1Bytes

/-!
Construct a plan directly from the domain's input bytes and the two actual
channels.  The launch fixes the split, packet order and per-reader bases.
A checked walk and its start words determine the end words, including
zero-length runs.  The packet order is proved before constructing a Plan.
-/
namespace Q1.Progress.Output.DLayout
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {B : Launch} {d : D} {ch : D → Chain.Channel}

private theorem byToken (B : Launch) (d c : D) (s : S) :
    (Bridge.packets B d c s).Pairwise (fun p q => p.token < q.token) := by
  unfold Bridge.packets
  dsimp only
  rw [List.pairwise_map]
  exact ((B.slice c).ordered d s).imp (fun lt => Nat.add_lt_add_left lt _)

theorem streams (a : Direct.Bytes B d) (c : D) (s : S) :
    Bridge.packets B d c s = Safe.packets a.src B.length B.cut c s := by
  have mem (p : Chain.Packet) :
      p ∈ Bridge.packets B d c s ↔ p ∈ Safe.packets a.src B.length B.cut c s := by
    rw [Bridge.packetMem]
    simp only [Safe.packets,List.mem_map,List.mem_filter,List.mem_range,Bool.and_eq_true,
      decide_eq_true_eq,bne_iff_ne]
    constructor
    · rintro ⟨lt,part,mask,nz⟩
      have eq := (a.matchesMask s _ lt).trans mask
      exact ⟨p.token,⟨lt,part,eq.symm ▸ nz⟩,by rw [eq]⟩
    · rintro ⟨t,⟨lt,part,nz⟩,rfl⟩
      exact ⟨lt,part,(a.matchesMask s t lt).symm,nz⟩
  let lt := fun p q : Chain.Packet => p.token < q.token
  have left := byToken B d c s
  have right : (Safe.packets a.src B.length B.cut c s).Pairwise lt := by
    rw [Safe.packets,List.pairwise_map]
    exact List.pairwise_lt_range.filter _
  have distinct {p q : Chain.Packet} (h : lt p q) : p ≠ q :=
    fun e => Nat.ne_of_lt h (congrArg Chain.Packet.token e)
  have perm := (List.perm_ext_iff_of_nodup (left.imp distinct) (right.imp distinct)).mpr mem
  exact perm.eq_of_pairwise (fun _ _ _ _ x y => (Nat.lt_asymm x y).elim) left right

/-- Only the rank bases and encoded starts must be supplied as layout data.
The history provider is separately responsible for linking sends, reports
and grants to the run. `Logged` below binds the entire scan order. -/
structure Channels (B : Launch) (d : D) (ch : D → Chain.Channel) : Prop where
  streams : ∀ c, (ch c).p = Bridge.packets B d c
  valid : ∀ c, (ch c).Valid
  rank : ∀ c r s, ((ch c).path r).out.record.p.rankBase s =
    if s = 0 then 0 else (sourceKeys B d r 0).length
  start : ∀ c r s, ((ch c).path r).out.record.p.start s = (B.words c d r s).nvlStart

/-- Canonical metadata for a walk constructor. -/
def metadata (B : Launch) (d c : D) (r : R) : Q.Prefix where
  rankBase s := if s = 0 then 0 else (sourceKeys B d r 0).length
  start s := (B.words c d r s).nvlStart
  finish s := (B.words c d r s).nvlEnd

theorem fromMetadata (packet : ∀ c, (ch c).p = Bridge.packets B d c)
    (valid : ∀ c, (ch c).Valid)
    (header : ∀ c r, ((ch c).path r).out.record.p = metadata B d c r) :
    Channels B d ch :=
  ⟨packet,valid,fun c r s => congrArg (fun p : Q.Prefix => p.rankBase s) (header c r),
    fun c r s => congrArg (fun p : Q.Prefix => p.start s) (header c r)⟩

theorem countSource (B : Launch) (d : D) (r : R) (s : S) :
    (sourceKeys B d r s).length =
    (B.slice 0).rowCount d r s + (B.slice 1).rowCount d r s := by
  rw [splitSource,List.length_append,Output.length,Output.length]

namespace Channels
variable (h : Channels B d ch)
include h

theorem targets (c : D) (r : R) (s : S) :
    ((ch c).queue r).targets s = Chain.selected (Bridge.packets B d c) r s := by
  have walk := (h.valid c).route r
  have left := (Q.Record.valid walk.sample.1).route.order s
  have right : (Chain.selected (ch c).p r s).Pairwise (· < ·) := by
    rw [h.streams c,Chain.selected,List.pairwise_map]
    exact (byToken B d c s).filter _
  have perm := (List.perm_ext_iff_of_nodup (left.imp (fun lt => Nat.ne_of_lt lt))
    (right.imp (fun lt => Nat.ne_of_lt lt))).mpr (fun t => (walk.target s t).symm)
  rw [← h.streams c]
  exact perm.eq_of_pairwise (fun _ _ _ _ x y => (Nat.lt_asymm x y).elim) left right

theorem width (c : D) (r : R) (s : S) :
    (((ch c).queue r).targets s).length = (B.slice c).rowCount d r s := by
  rw [h.targets]
  simp [Chain.selected,Bridge.packets,List.filter_map,Function.comp_def,Input.rowCount]

theorem length (c : D) (r : R) :
    ((ch c).queue r).n = (B.slice c).rows d r := by
  rw [← (Q.Record.valid ((h.valid c).route r).sample.1).route.size,
    h.width,h.width,Input.rows_eq]

theorem finish (c : D) (r : R) (s : S) :
    ((ch c).path r).out.record.p.finish s = (B.words c d r s).nvlEnd := by
  let p := ((ch c).path r).out.record.p
  have checked : p.matchesQ ((ch c).queue r) :=
    Q.Record.prefixOK ((h.valid c).route r).sample.1
  have span : (p.start s - p.finish s).toNat = (B.slice c).rowCount d r s :=
    (p.amount checked s).trans (h.width c r s)
  have order : p.finish s ≤ p.start s := (checked s).1.2.1
  have start : p.start s = (B.words c d r s).nvlStart := h.start c r s
  have ends : (B.words c d r s).nvlEnd =
      (B.words c d r s).nvlStart - ((B.slice c).rowCount d r s : Int) := by
    simp [Launch.words,Input.encode] <;> omega
  change p.finish s = _
  rw [ends,← start]
  omega

theorem bound (r : R) (s : S) : (sourceKeys B d r s).length < 2^31 := by
  have checked := Q.Record.prefixOK ((h.valid 1).route r).sample.1
  have lo : -(2^31 : Int) ≤ ((ch 1).path r).out.record.p.finish s := (checked s).1.1
  rw [h.finish] at lo
  rw [countSource]
  simp [Launch.words,Input.encode] at lo
  omega

theorem adjacent (r : R) :
    Safe.adjacent ((ch 0).path r).out.record.p ((ch 1).path r).out.record.p := by
  refine ⟨h.rank 0 r 0,?_,fun s => ⟨(h.start 0 r s).trans (B.adjacent d r s).2.2.1,
    (h.finish 0 r s).trans ((B.adjacent d r s).2.2.2.1.trans (h.start 1 r s).symm),
    (h.rank 0 r s).trans (h.rank 1 r s).symm⟩⟩
  rw [h.rank,h.finish]
  simp [countSource,Q.Prefix.decode,Launch.words,Input.encode] <;> omega

theorem base (c : D) (r : R) (s : S) :
    ((ch c).queue r).base s = Output.base B d r s c := by
  have checked := Q.Record.prefixOK ((h.valid c).route r).sample.1
  rw [← (checked s).2.1,Q.Prefix.seed,h.rank,h.start,Output.base]
  apply congrArg (Nat.add _)
  unfold Q.Prefix.decode N9.ForwarderBatch.decodePrefix
  omega

end Channels

/-- A packet's padding is keyed by the same original token as its payload.
No archived interleaving, ready-made Plan or execution is used. -/
def plan (a : Direct.Bytes B d) (h : Channels B d ch) : Safe.Plan where
  n := B.length
  cut := B.cut
  src := a.src
  lo := a.lo
  experts := a.experts
  pad c s i := a.pad s (Chain.get (ch c).p s i).token
  chan := ch
  legal := a.legal
  streams c s := (congrFun (h.streams c) s).trans (streams a c s)
  valid := h.valid
  starts := h.adjacent

theorem input (a : Direct.Bytes B d) (h : Channels B d ch) :
    Bridge.InputMatch B d (plan a h) :=
  ⟨fun _ => rfl,fun _ _ _ => Iff.rfl,a.matchesMask⟩

theorem size (a : Direct.Bytes B d) (h : Channels B d ch) (r : R) :
    (plan a h).size r = (keys B d r).length := by
  change ((ch 1).queue r).base 1 + (((ch 1).queue r).targets 1).length = _
  rw [h.base,h.width,Output.base,keys,List.length_append,countSource B d r 1]
  simp [Launch.words,N9.ForwarderBatch.decodePrefix,Input.encode] <;> omega

variable {v : Pair.Trace B} {n : Nat} {r : R} {e : Item}

def Logged (v : Pair.Trace B) (n : Nat) (d : D) (ch : D → Chain.Channel) : Prop :=
  ∀ c r, Chain.examined ((ch c).path r).log = Bridge.votes (v.channel c) d r n

theorem aligned (a : Direct.Bytes B d) (h : Channels B d ch)
    (cold : v.state 0 = Pair.initial B) (done : Done v n)
    (logged : Logged v n d ch) (r : R) :
    Bridge.Aligned v n d (plan a h) r :=
  ⟨cold,done,input a h,fun c => logged c r⟩

theorem packed (a : Direct.Bytes B d) (h : Channels B d ch)
    {j : (plan a h).Event r} (x : Actual v d r n e)
    (m : Bridge.Matches B d e (plan a h) r j) :
    ((plan a h).packed j.1).value e.source e.ticket =
      Chain.packed e.source (a.src e.source (e.key B).2) (a.pad e.source (e.key B).2) := by
  have token : (Chain.get (ch j.1).p e.source e.ticket).token = (e.key B).2 := by
    rw [← m.1]
    change (Chain.get ((plan a h).chan e.point.channel).p e.source e.ticket).token = _
    rw [Chain.get,(input a h).atTicket x.member x.locate]
    rfl
  change Chain.packed e.source (a.src e.source (Chain.get (ch j.1).p e.source e.ticket).token)
    (a.pad e.source (Chain.get (ch j.1).p e.source e.ticket).token) = _
  rw [token]

theorem selectedPacked (a : Direct.Bytes B d) (h : Channels B d ch)
    {j : (plan a h).Event r} (x : Actual v d r n e)
    (m : Bridge.Matches B d e (plan a h) r j) :
    let t := (ch j.1).selectedAt r j.2
    ((plan a h).packed j.1).value t.1 t.2 =
      Chain.packed e.source (a.src e.source (e.key B).2) (a.pad e.source (e.key B).2) := by
  have atJ : (ch j.1).selectedAt r j.2 = (e.source,e.ticket) := m.2.2.1
  dsimp only
  rw [atJ]
  exact packed a h x m

theorem wire (a : Direct.Bytes B d) (h : Channels B d ch)
    (x : Direct.Row v d n) {j : (plan a h).Event x.r}
    (m : Bridge.Matches B d x.item (plan a h) x.r j) :
    Chain.unpack (((plan a h).packed j.1).value x.item.source x.item.ticket) = a.wire x :=
  congrArg Chain.unpack (packed a h x.actual m)

theorem queueWire (a : Direct.Bytes B d) (h : Channels B d ch)
    (x : Direct.Row v d n) {j : (plan a h).Event x.r}
    (m : Bridge.Matches B d x.item (plan a h) x.r j) :
    Q.wire ((plan a h).input x.r) ((plan a h).q j.1 x.r) j.2 = a.wire x := by
  funext f
  have link := ((plan a h).packed j.1).link x.r j.2 f
  dsimp only at link
  rw [m.2.2.1] at link
  exact link.symm.trans (congrFun (wire a h x m) f)

#assert_proof_axioms streams
#assert_proof_axioms fromMetadata
#assert_proof_axioms countSource
#assert_proof_axioms Channels.targets
#assert_proof_axioms Channels.width
#assert_proof_axioms Channels.length
#assert_proof_axioms Channels.finish
#assert_proof_axioms Channels.bound
#assert_proof_axioms Channels.adjacent
#assert_proof_axioms Channels.base
#assert_proof_axioms input
#assert_proof_axioms size
#assert_proof_axioms aligned
#assert_proof_axioms packed
#assert_proof_axioms selectedPacked
#assert_proof_axioms wire
#assert_proof_axioms queueWire
#print axioms aligned
#print axioms packed
#print axioms queueWire
end Q1.Progress.Output.DLayout
