import DStrong

/-!
The per-reader arithmetic gate depends only on the input and its masks.
The same condition is necessary for a pair of matching plans, even if
their construction is left to the caller. No pointer arithmetic, device
allocation or wraparound guarantee for unrelated counters is inferred.
-/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}

def Within (B : Launch) : Prop :=
  ∀ d r, (B.slice 0).rows d r + (B.slice 1).rows d r ≤ 44739242

theorem within_iff (B : Launch) : Within B ↔ ∀ d, Output.Evening.Fits B d := by
  constructor
  · intro h d r
    exact (DLayout.fits_iff B d r).mpr (by rw [sizeEq]; exact h d r)
  · intro h d r
    have bound := (DLayout.fits_iff B d r).mp (h d r)
    rw [sizeEq] at bound
    exact bound

theorem Within.fits (h : Within B) : ∀ d, Output.Evening.Fits B d :=
  (within_iff B).mp h

theorem within_total (h : B.length 0 + B.length 1 ≤ 44739242) : Within B :=
  (within_iff B).mpr (Dispatch.enough h)

/-- Count marked original tokens. This computation uses neither channel
boundaries nor receive events. It also works for a zero-length source. -/
def hits (B : Launch) (d : D) (r : R) (s : S) : Nat :=
  ((List.range (B.length s)).filter (fun t => (B.mask s d t).val.testBit r.val)).length

theorem hits_eq (B : Launch) (d : D) (r : R) :
    (B.slice 0).rows d r + (B.slice 1).rows d r = hits B d r 0 + hits B d r 1 := by
  rw [← sizeEq,keys,List.length_append]
  simp only [sourceKeys,List.length_map,hits]

theorem within_masks (B : Launch) :
    Within B ↔ ∀ d r, hits B d r 0 + hits B d r 1 ≤ 44739242 := by
  unfold Within
  simp only [hits_eq]

theorem Within.width (h : Within B) (d c : D) (r : R) (s : S) :
    (Output.base B d r s c + (B.slice c).rowCount d r s) * 96 < 2^32 ∧
    -(2^31 : Int) < (DLayout.metadata B d c r).finish s ∧
    (DLayout.metadata B d c r).finish s ≤ (DLayout.metadata B d c r).start s ∧
    (DLayout.metadata B d c r).start s < 0 ∧
    Q.Prefix.decode ((DLayout.metadata B d c r).finish s) =
      Q.Prefix.decode ((DLayout.metadata B d c r).start s) + (B.slice c).rowCount d r s :=
  ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 96 (DLayout.extent B d c r s)) (h.fits d r),
    DLayout.limits (B := B) (d := d) (r := r) (h.fits d r) c s⟩

/-- Matching the actual payload on both domains imposes exactly this
arithmetic gate in the model. The forward implication constructs the
two plans on one fair trace at the RC cut, with the specified input. -/
def HasPlans (u : DLayout.SharedInput B) : Prop :=
  let trace := Native.Joint.Execute.actual B
  ∃ n, Cut trace n ∧ Fixed trace n ∧ ∃ b : Consumer.Both trace n u, Consumer.Rings b

theorem plans_iff (u : DLayout.SharedInput B) : Within B ↔ HasPlans u := by
  constructor
  · intro h
    obtain ⟨n,cut,fixed⟩ := common (v := Native.Joint.Execute.actual B) rfl
      (Native.Joint.Execute.fair B)
    have p := Q1.Progress.Evening.actual B n
    exact ⟨n,cut,fixed,Entrance.channels u p cut.done h.fits,Entrance.rings u p cut.done h.fits⟩
  · rintro ⟨_,_,_,b,_⟩
    exact (within_iff B).mpr (fun d r => (Provided.layout (b d)).fits r)

/-- No incoming packets and incoming packets all skipped are both supported.
A skipped packet retains its inspection, skip, report and announcement even
when the published row count remains identically zero. -/
def EmptyQueues (v : Pair.Trace B) (n : Nat) : Prop :=
  ∀ c d r, (B.slice c).rows d r = 0 →
    ((v.state n c).ports d r).retired = true ∧
    (v.channel c).Account d r n ∧
    (∀ b, issued (v.channel c) d r b = 0 ∧ posted (v.channel c) d r b = 0 ∧
      taken (v.channel c) d r b = 0 ∧ pending (v.channel c) d r b = none) ∧
    (∀ b j, recover v d r b ⟨c,j⟩ = none) ∧
    ∀ s k, k < (B.slice c).total d s → DispatchNegative.EmptyLine (v.channel c) d r s k n

theorem emptyQueues (cut : Cut v n) : EmptyQueues v n := by
  intro c d r zero
  have start := Native.coldChannel v cut.cold c
  have stop := cut.done.complete c
  exact ⟨stop.retired d r,(v.channel c).account start d r (stop.retired d r),
    DispatchNegative.zeroState (v.channel c) zero,DispatchNegative.zeroLookup cut.cold zero,
    fun _ _ lt => DispatchNegative.emptyLine start stop zero lt⟩

/-- A host may derive selection from the original expert IDs instead of
accepting masks as independent routing inputs. -/
def Chosen (u : DLayout.SharedInput B) (d : D) (r : R) (s : S) (t : Nat) : Prop :=
  t < B.length s ∧ ∃ k : K, u.lo d r ≤ u.data s t (1544+k.val) ∧
    u.data s t (1544+k.val) < u.lo d r + u.experts d r

theorem wants_iff (route : u.Routed) (d : D) (r : R) (s : S) (t : Nat) :
    wants B d r s t ↔ Chosen u d r s t :=
  ⟨fun h => ⟨h.1,(route s t h.1 d r).mp h.2⟩,
   fun h => ⟨h.1,(route s t h.1 d r).mpr h.2⟩⟩

variable {fit : ∀ d, Output.Evening.Fits B d}
  {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
  (q : Entrance.Supplied u fit h done)

def ByExpert : Prop :=
  ∀ d r s t,
    (Chosen u d r s t ↔ q.Account d r s t) ∧
    (∀ f b, Lookup.answer q.observers d r s t f = some b ↔
      Chosen u d r s t ∧ b = Q.spec ((u.bytes d).input r) s t f) ∧
    ∀ f, Lookup.answer q.observers d r s t f = none ↔ ¬ Chosen u d r s t

theorem byExpert_iff : u.Routed ↔ ByExpert q := by
  constructor
  · intro route d r s t
    have eq := wants_iff route d r s t
    refine ⟨eq.symm.trans (q.byKey d r s t).1,?_,?_⟩
    · intro f b
      rw [q.checked.2.1.read d r s t f b,eq]
    · intro f
      rw [(q.byKey d r s t).2 f,eq]
  · intro view s t lt d r
    have eq := (q.byKey d r s t).1.trans (view d r s t).1.symm
    exact ⟨fun bit => (eq.mp ⟨lt,bit⟩).2,fun hit => (eq.mpr ⟨lt,hit⟩).2⟩

/-- On the mapped output cells the entire support of non-initializing
writes is determined by the masks. This includes unused rows. -/
def Footprint : Prop :=
  ∀ d r i f, (∃ w, EveningC.Fields.regularAt q.source.g.p w
      ((q.source.m d).addr (.output r i f))) ↔ i < hits B d r 0 + hits B d r 1

theorem footprint : Footprint q := by
  intro d r i f
  rw [EveningC.Fields.mappedRowsDone (q.source.provider d) done.complete r i f,sizeEq,hits_eq]

theorem noAnswers (d : D) (r : R) (zero : ∀ c, (B.slice c).rows d r = 0) :
    ∀ s t f, Lookup.answer q.observers d r s t f = none := by
  intro s t f
  apply ((q.byKey d r s t).2 f).mpr
  intro yes
  obtain ⟨e,a,_⟩ := (q.byKey d r s t).1.mp yes
  have absent : recover v d r n e.point = none :=
    DispatchNegative.zeroLookup h.cold (zero e.point.channel) n e.point.index
  rw [readItem h.cold a] at absent
  contradiction

open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

/-- Signed interpretation of the host samples. The weight is a bit
pattern. The expert-interval width hypothesis is independent of Within. -/
def SignedHost : Prop :=
  ∀ d, ∀ x : Direct.Row v d n, ∀ k : K,
    u.lo d x.r + u.experts d x.r < 2147483648 →
    let read := fun f => q.source.g.x.readValue (DHost.sample (q.observers.host d) x f)
    let raw := u.data x.item.source (x.item.key B).2
    (Nvl.Pack.signed (read (.idx k)),read (.weight k)) =
      Nvl.Pack.spec (u.lo d x.r) (u.experts d x.r) (Nvl.Pack.signed (raw (1544+k.val)))
        (raw (1548+k.val))

theorem signedHost : SignedHost q := by
  intro d x k small
  have raw (i : Nat) (bound : 1544 ≤ i) :
      EveningC.Fields.source (u.bytes d) x i = u.data x.item.source (x.item.key B).2 i := by
    change u.src d x.item.source (x.item.key B).2 i = _
    rw [DLayout.SharedInput.src,ite_eq_right (by omega)]
  have top := EveningC.Fields.signedTop (u.bytes d) x k small
  rw [raw (1544+k.val) (by omega),raw (1548+k.val) (by omega)] at top
  have seen := fun f => (q.checked.1.same d x f).2.1.value
  dsimp only
  rw [seen (.idx k),seen (.weight k)]
  exact top

#assert_proof_axioms within_iff
#assert_proof_axioms Within.fits
#assert_proof_axioms within_total
#assert_proof_axioms hits_eq
#assert_proof_axioms within_masks
#assert_proof_axioms Within.width
#assert_proof_axioms plans_iff
#assert_proof_axioms emptyQueues
#assert_proof_axioms wants_iff
#assert_proof_axioms byExpert_iff
#assert_proof_axioms footprint
#assert_proof_axioms noAnswers
#assert_proof_axioms signedHost
#print axioms plans_iff
#print axioms byExpert_iff
#print axioms emptyQueues
#print axioms footprint
#print axioms signedHost
end Q1.Progress.Output.Dispatch.Late
