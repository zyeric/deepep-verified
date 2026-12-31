import NTReusePast
import EVSevenTrace

/-! A wrapped ingress ticket on the original completed seven-row trace. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join Definite
set_option maxRecDepth 65536
set_option maxHeartbeats 240000

private theorem repackTake {a : CommVerify.DeepEP.Normal.Chain.Channel}
    {ok : a.Valid} {c : D} {p q : a.Packing} (eq : p = q) (j : a.Joint ok c p) (s : D)
    (r : Reader) (i : a.T s) (b : ByteIx) (x : j.flow.E s)
    (same : (j.flow.graph s).take r true i b = x) :
    ((Original.changePack eq j).flow.graph s).take r true i b =
      ByteIndex.repackEvent eq j s x := by
  cases eq
  exact same

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "z" => W2.Rise.model u fit h done
local notation "event0" => IngressLabel.event u fit h done
local notation "ch0" => channels u h done fit
local notation "parts0" => Original.parts ch0 (Entrance.run ch0)
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

private theorem ingressIsTake (d : D) (r : Reader) (j : (Consumer.plan ch0 d).Event r) (b : ByteIx) :
    ((z).placed.received d).ingress j b =
      event0 d j.1 (Capture.origin (Consumer.plan ch0 d) j).1
        (.take r true (Capture.index (Consumer.plan ch0 d) j) b) := by
  let c := j.1
  let s := (Capture.origin (Consumer.plan ch0 d) j).1
  let i := Capture.index (Consumer.plan ch0 d) j
  change ByteIndex.embed u fit h done d c s (((parts0 d c).flow.graph s).take r true i b) =
    ByteIndex.embed u fit h done d c s (ByteIndex.memEvent u fit h done d c s (.take r true i b))
  apply congrArg (ByteIndex.embed u fit h done d c s)
  exact repackTake (Original.packing ch0 d c) (((Entrance.run ch0) d).run c) s r i b _ rfl

private theorem castTake (d c s₀ s : D) (r₀ r : Reader) (b : ByteIx)
    (i₀ : ((Consumer.plan ch0 d).chan c).T s₀) (i : ((Consumer.plan ch0 d).chan c).T s)
    (src : s₀ = s) (reader : r₀ = r) (num : i₀.val = i.val) :
    event0 d c s₀ (.take r₀ true i₀ b) = event0 d c s (.take r true i b) := by
  subst s₀
  subst r₀
  rw [show i₀ = i from Fin.ext num]

/-- A linked native payload take enters exactly at the chosen visit's
    copy clock. The ticket is its absolute source ticket, distinct from
    the compressed peer position and the original token number. -/
theorem locatedTake (q0 : Posting v) {d : D} (x : Visit v d n)
    (c s : D) (r : Reader) (q : Nat) (key : EveningC.Identifies x.row c s r q) :
    ∃ i : ((Consumer.plan ch0 d).chan c).T s, i.val = q ∧
      ((CommVerify.DeepEP.Normal.Chain.get ((Consumer.plan ch0 d).chan c).p s i.val).mask.testBit r.val = true) ∧
      ∀ b k, Live z q0 k (.inl (event0 d c s (.take r true i b))) ↔ x.clock.copy < k := by
  let control := Provided.ledger (ch0 d) (rings u h done fit d)
  have walk := DLayout.aligned (u.bytes d) (Provided.layout (ch0 d))
    h.cold done.complete control.votes
  obtain ⟨⟨c0,j⟩,link,_⟩ := Capture.locate walk x.row
  have cEq : c0 = c := link.matched.1.symm.trans key.channel
  subst c0
  let at0 : (Consumer.plan ch0 d).Event x.row.r := ⟨c,j⟩
  let old := Capture.index (Consumer.plan ch0 d) at0
  have atKey : Capture.origin (Consumer.plan ch0 d) at0 = (s,q) :=
    link.matched.2.2.1.trans (by rw [key.sender,key.absolute])
  have sourceEq := congrArg Prod.fst atKey
  have ticketEq : old.val = q := congrArg Prod.snd atKey
  have inRange : q < ((Consumer.plan ch0 d).chan c).n s := by
    have lt := old.isLt
    change old.val < ((Consumer.plan ch0 d).chan c).n (Capture.origin (Consumer.plan ch0 d) at0).1 at lt
    rw [ticketEq,sourceEq] at lt
    exact lt
  let i : ((Consumer.plan ch0 d).chan c).T s := ⟨q,inRange⟩
  have hit := ((((Consumer.plan ch0 d).valid c).route x.row.r).position j).2.1
  change (CommVerify.DeepEP.Normal.Chain.get ((Consumer.plan ch0 d).chan c).p
      (Capture.origin (Consumer.plan ch0 d) at0).1 old.val).mask.testBit x.row.r.val = true at hit
  rw [ticketEq,sourceEq,key.reader] at hit
  refine ⟨i,rfl,hit,fun b k => ?_⟩
  have same : ((z).placed.received d).ingress at0 b = event0 d c s (.take r true i b) := by
    rw [ingressIsTake u fit h done d x.row.r at0 b]
    change event0 d c (Capture.origin (Consumer.plan ch0 d) at0).1 (.take x.row.r true old b) = _
    exact castTake u fit h done d c _ s x.row.r r b old i sourceEq key.reader ticketEq
  have mark := W2PO.Sparse.Window.allHits z d c x.row.r j b
  have clocks := (Provided.anchor (ch0 d) x.line link.matched).1 b
  rw [(z).placed.anchored] at mark
  have named : W2PO.Sparse.Window.Labels (z).placed (((z).placed.received d).ingress at0 b) x.clock.copy :=
    (congrArg (fun t : Nat => W2PO.Sparse.Window.Labels (z).placed (((z).placed.received d).ingress at0 b) t) clocks).mp mark
  rw [same] at named
  have mark0 : W2.Full.Combined z (event0 d c s (.take r true i b)) x.clock.copy := .inl named
  obtain ⟨_,_,_,cuts,_,_,_⟩ := W2.Rise.usable u fit h done
  exact cuts.family.exactAt _ _ mark0 k

open Independent (good fits)
local notation "u0" => Independent.payload
local notation "p0" => Posting.now good

/-- Absolute landing tickets 0 and 4 of one fiber reach the same slot.
    The second visit pays for the first on the same Recorded execution,
    while the original reference calendar defers the first metadata take
    past a cut where the second put is already visible. -/
theorem reuseTrace :
    ∃ m, ∃ h : Provider good m, ∃ first : First good m,
      let v0 := W2.Rise.model u0 fits h first.1
      ∃ H Y, ∃ x y : Visit good 0 m,
        Definite.Certified u0 fits h first.1 p0 H Y ∧ TwoVersions v0 p0 H Y x y ∧
        let k := y.clock.finish
        let plan := Consumer.plan (channels u0 h first.1 fits) 0
        ∃ i j : (plan.chan 1).T 0, i.val = 0 ∧ j.val = 4 ∧
          let b : ByteIx := ⟨1536,by decide⟩
          let a : Carrier v0 p0 := .inl (IngressLabel.event u0 fits h first.1 0 1 0 (.take 1 false i b))
          let w : Carrier v0 p0 := .inl (IngressLabel.event u0 fits h first.1 0 1 0 (.put j b))
          ¬ good.Finished k ∧ ¬ Live v0 p0 k a ∧ Live v0 p0 k w ∧
          ByteTighten.Adjacent (maskP (WireBridge.base v0 p0 H) (Live v0 p0 m))
            (dormant u0 fits h first.1 p0) (serial u0 fits h first.1 p0) a w ∧
          ¬ ∃ Z : Execution (Carrier v0 p0 ⊕ Pulse.Node) Nat,
            _root_.W2.Mask.Past Z (WireBridge.slice v0 p0 k) ∧
            Neighbors u0 fits h first.1 p0 H m (Fuse.dataPart (maskX Z (WireBridge.slice v0 p0 m))) := by
  obtain ⟨m,h,first,_,H,Y,cert,_,x,y,two,_⟩ := sevenTrace
  let fin := first.1
  let plan := Consumer.plan (channels u0 h fin fits) 0
  obtain ⟨i,i0,_,_⟩ := locatedTake u0 fits h fin p0 x 1 0 1 0 two.visits.first
  obtain ⟨j,j4,hit,dates⟩ := locatedTake u0 fits h fin p0 y 1 0 1 4 two.visits.second
  let byte : ByteIx := ⟨1536,by decide⟩
  have oldRead : (plan.chan 1).needed 1 0 i byte false := by
    change 1536 ≤ 1536 ∧ 1536 < 1544
    decide
  have newRead : (plan.chan 1).needed 1 0 j byte true := hit
  have step : j.val = i.val + 4 := by rw [i0,j4]
  have before : y.clock.copy < y.clock.finish := by
    obtain ⟨_,a,b,c,d⟩ := y.line.path.order
    exact Nat.lt_trans a (Nat.lt_trans b (Nat.lt_trans c d))
  have openCut : ¬ good.Finished y.clock.finish :=
    fun stop => Nat.not_lt_of_ge (first.2 _ stop) y.line.ended
  have putLive := reusePutLive u0 fits h fin (p:=p0) y.clock.finish 0 1 0 1 true j byte
    newRead ((dates byte y.clock.finish).mpr before)
  have g := cert.call.result.recorded
  have full := (g.full m).mpr (Nat.le_refl m)
  have near := fourTicketAdjacent u0 fits h fin g m 0 1 0 1 false i j byte oldRead step (full _) (full _)
  have absent := fun hit => openCut ((metadataLiveIff u0 fits h fin p0 _ 0 1 0 1 i byte).mp hit)
  refine ⟨m,h,first,H,Y,x,y,cert,two,i,j,i0,j4,openCut,absent,putLive,near,?_⟩
  rintro ⟨Z,past,neighbors⟩
  have edge := neighbors.2 _ _ near
  exact metadataReuseBlocked u0 fits h fin (p:=p0) y.clock.finish 0 1 0 1 i j byte openCut putLive
    Z past edge.2.2

#assert_proof_axioms locatedTake
#assert_proof_axioms reuseTrace

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
