import ECWhole

/-! Cross-component timing comes from the original clock. Each actual
landing load at tick copy is strictly before its private fill at the same
tick. Reuse returns before admission of a new packet, even if the new
packet has not yet reached the receiver. -/
namespace EveningC.Whole
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal (F Use)
open CommVerify.EventGraph
open SerialCut

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
  (cold : v.state 0 = Pair.initial B) (a : ∀ d, Bytes B d)
local notation "s0" => merged cold n a
local notation "p0" => program (merged cold n a)
local notation "y0" => execution (merged cold n a)
local notation "m0" => mapping v d n
local notation "w0" => gear v d n

theorem active {e : Reference.Event v n} (wr : (p0).access (.inr e) = .write) :
    Reference.access e = .write := by
  change (if keep (Reference.addr e) then Reference.access e else Access.other) = .write at wr
  split at wr
  · exact wr
  contradiction

theorem buffer (n : Nat) (d : D) :
    Buffer (program (merged cold n a)) (execution (merged cold n a)) (gear v d n) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ h => h,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  rintro x f (i|e) wr loc
  · contradiction
  obtain ⟨y,same,rfl⟩ := Reference.fillWriters x f e (active cold a wr) (Sum.inr.inj loc)
  exact .inr (.inl ⟨y,same,rfl⟩)

include cold in
theorem touch (x : Row v d n) (f : F) :
    Reuse.Projection.AtRead v d n x.item.point.channel x.item.source x.r
      x.item.ticket .copy x.item.clock f := by
  have h := Reference.clocked cold x
  have time := h.ordered
  have tick := h.action
  exact ⟨.copy x.actual.action.event,by omega,.inl rfl⟩

theorem incoming (x : Row v d n) (f : F) :
    (y0).readValue ((m0).read x (.rdma f)) = (a d).wire x f := by
  have input := touch cold x f
  exact (credit (X := y0) cold n a d).word (f := f) (landing cold n a d) cold
    (valid cold n a) (raw cold n a d) input.1 input.2.1 input.2.2
    (Reference.clocked cold x).token

theorem flight (n : Nat) (d : D) :
    Capture (program (merged cold n a)) (execution (merged cold n a)) (mapping v d n) (gear v d n) := by
  have orig := Reference.flight (Reference.consistentAt cold a n) d
  refine ⟨cold,valid cold n a,buffer cold a n d,orig.visit,orig.tagged,orig.waited,
    fun x f => (incoming cold a x f).symm,?_,
    fun x f => liftRight (orig.arrived x f),fun x => liftRight (orig.issued x),
    fun x f => liftRight (orig.reads x f),fun x f rd => liftRight (orig.returns x f rd),
    fun x y i j l r o t f => liftRight (orig.again x y i j l r o t f)⟩
  intro x f
  apply Link.localOrder
  change lt (2*x.item.clock,0) (2*(Reference.clock cold x).copy,1)
  rw [(Reference.clocked cold x).action]
  exact .inr ⟨rfl,Nat.zero_lt_one⟩

theorem ready (x : Row v d n) :
    Visibility p0 y0 m0 w0 x := by
  have orig := Reference.handoffs cold a (execution (Reference.schedule cold n a)) d
  cases orig.ready x _ (Reference.clocked cold x) with
  | full covered complete ann obs =>
    exact .full covered (fun f => liftRight (complete f)) (liftRight ann) (liftRight obs)
  | independent before => exact .independent (fun f => liftRight (before f))

theorem paths (n : Nat) (d : D) :
    Handoffs (program (merged cold n a)) (execution (merged cold n a)) (mapping v d n) (gear v d n) := by
  have orig := Reference.handoffs cold a (execution (Reference.schedule cold n a)) d
  refine ⟨?_,?_,fun x f => liftRight (orig.deposit x f),fun x _ _ => ready cold a x,
    fun x u => liftRight (orig.beginRead x u),fun x u => liftRight (orig.endRead x u),
    fun x y i j l r o s t f => liftRight (orig.reusePeer x y i j l r o s t f),
    fun x b => liftRight (orig.receiverFill x b),fun x b => liftRight (orig.receiverRead x b),
    fun x y same old b => liftRight (orig.reuseTile x y same old b),
    fun x f => liftRight (orig.result x f),fun x b => liftRight (orig.hidden x b),
    fun x f u dep => liftRight (orig.scalar x f u dep)⟩
  · intro x _ _ f
    exact .localOrder (twice (Reuse.Projection.supply cold (a d) (touch cold x f)))
  intro x y i j l r _ _ _ ltTime f
  have pack : Reuse.Reserved v d n y.item.point.channel y.item.source
      y.item.ticket y.item.token j.pack := by
    have times := r.ordered
    exact ⟨by omega,r.installation.pack,r.installation.token,r.installation.identity⟩
  apply Link.localOrder
  change lt (2*(Reference.clock cold x).wait,0) (double (Reuse.Projection.stamp v d n
    (.put y.item.point.channel y.item.source y.item.ticket f)))
  rw [Reference.ofLine (cold := cold) l,Reuse.Projection.putTime pack]
  exact .inl (show 2*i.wait < 2*j.pack by omega)

#assert_proof_axioms flight
#assert_proof_axioms paths
#print axioms paths
end EveningC.Whole
