import AMCellIncomparable
import AMRobustTest

/-! The canonical completion extension puts every output store before
every appended host sample. Logical fetches carry each row's own finish
stamp. Different finishes therefore force some mapped physical edges
to run backwards on every clock, even the initial one. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Event Posting Issue Ended byCut emit fetch)
open Q1.Progress.Evening (Provider)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d d' : D}

section Physical
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => Dispatch.atCut h.cold done
local notation "initial0" => W2PO.Sparse.initial b0 (Entrance.run b0) size0 (standard b0) (calls b0)
local notation "g0" => W2PO.Sparse.shell b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "o0" => W2PO.Sparse.readers b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0

private theorem keepShell (i j : (g0).E) (edge : (g0).x.cause i j) :
    (model0).source.g.x.cause ⟨false,i⟩ ⟨false,j⟩ :=
  W2PO.Hull.keep (W2PO.Hull.keep (.inr (.both edge)))

/-- Use the actual source of the first host read to locate its store.
Both append operations preserve this store, independently of the two
destination domains and the fields. -/
theorem outputBeforeHost (x : Direct.Row v d n) (y : Direct.Row v d' n) (f g : F) :
    (model0).source.g.x.cause (((model0).source.m d).writer x (.output f))
      (((model0).source.m d').read y (.output g)) := by
  have source := (queueNames model0 x f).2.2.1.source
  rw [← source,canonicalHost u fit h done d' y g]
  apply keepShell u fit h done
    ((g0).x.readsFrom (DHost.sample ((o0).host d) x f))
    (DHost.sample ((o0).host d') y g)
  rcases two d with rfl|rfl <;> rcases two d' with rfl|rfl
  · exact True.intro
  · exact True.intro
  · change (DeviceView.nextGraph end0 initial0 0).x.cause
      ((((DeviceView.add end0 initial0 0).port 1).capture.map v n 1).write
        (.output x.r (x.item.row B 1 x.r) f) 0)
      (DHost.Append.Node.copy y.r (y.item.row B 0 y.r) g)
    rw [DeviceView.remap end0 initial0 0 1]
    exact True.intro
  exact True.intro

theorem outputSends (p : Posting v) (x y : Ended v) (f g : F) :
    Sends p (model0).source (emit p x f) (fetch p y g) := by
  obtain ⟨a,ha⟩ := ended h.cold done x
  obtain ⟨b,hb⟩ := ended h.cold done y
  let left : Port v n := ⟨_,a,.data (.output f)⟩
  let right : Port v n := ⟨_,b,.data (.output g)⟩
  rw [← ha,← hb]
  exact ⟨_,_,.wr left,.rd right,outputBeforeHost u fit h done a.row b.row f g⟩
end Physical

section Logical
variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (x y : Ended v) (f g : F)
local notation "trial" => raw u.bytes cold p

theorem outputStamps (tick : Issue v → Nat) :
    stamp (trial tick) (emit p x f) = x.last ∧ stamp (trial tick) (fetch p y g) = y.last := by
  change 2*x.last / 2 = x.last ∧ 2*y.last / 2 = y.last
  omega

theorem outputRobust_iff (C : (Issue v → Nat) → Prop) :
    RobustFor u cold p C (emit p x f) (fetch p y g) ↔ ((∃ t, C t) → x.last ≤ y.last) := by
  constructor
  · rintro ok ⟨t,mt⟩
    have le := ok t mt
    obtain ⟨a,b⟩ := outputStamps u cold p x y f g t
    rw [a,b] at le
    exact le
  intro ordered0 t mt
  obtain ⟨a,b⟩ := outputStamps u cold p x y f g t
  rw [a,b]
  exact ordered0 ⟨t,mt⟩
end Logical

variable {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}

structure NeverTimed (z : Supplied u fit h done) (p : Posting v) (i j : Event p) : Prop where
  edge : Sends p z.source i j
  reverse : ∀ t, stamp (raw u.bytes h.cold p t) j < stamp (raw u.bytes h.cold p t) i
  forbidden : ∀ C : (Issue v → Nat) → Prop, (∃ t, C t) → ¬ RobustFor u h.cold p C i j
  read : ¬ Robust u h.cold p i j
  delay : ¬ StrictRobust u h.cold p i j
  window : ¬ MaxRobust u h.cold p i j
  together : ∃ e f, Image p z.source i e ∧ Image p z.source j f ∧
    ∀ t k,
      let live := byCut (raw u.bytes h.cold p t) k
      live i ∧ live j ∧ (maskX z.source.g.x (W2.Full.prefixAt z k)).cause e f ↔ n ≤ k

theorem neverOutput (main : Endpoint (W2.Rise.model u fit h done)) (p : Posting v)
    (x y : Ended v) (f g : F) (late : y.last < x.last) :
    NeverTimed (W2.Rise.model u fit h done) p (emit p x f) (fetch p y g) := by
  have banned (C : (Issue v → Nat) → Prop) (yes : ∃ t, C t) :
      ¬ RobustFor u h.cold p C (emit p x f) (fetch p y g) :=
    fun ok => Nat.not_le_of_lt late ((outputRobust_iff u h.cold p x y f g C).mp ok yes)
  refine ⟨outputSends u fit h done p x y f g,?_,banned,
    banned _ ⟨_,(startDelay p).byRead⟩,banned _ ⟨_,startDelay p⟩,
    banned _ ⟨_,(startStrict u h.cold p).1⟩,?_⟩
  · intro t
    obtain ⟨a,b⟩ := outputStamps u h.cold p x y f g t
    rw [a,b]
    exact late
  obtain ⟨a,ha⟩ := ended h.cold done x
  obtain ⟨b,hb⟩ := ended h.cold done y
  let left : Port v n := ⟨_,a,.data (.output f)⟩
  let right : Port v n := ⟨_,b,.data (.output g)⟩
  rw [← ha,← hb]
  refine ⟨_,_,.wr left,.rd right,?_⟩
  intro t k live
  have cut := canonicalInterior u fit h done
  have host := canonicalHost u fit h done
  obtain ⟨_,write,out,_,_⟩ := fetchTimes cut main host a p t f k
  obtain ⟨read,_,_,_,sample,_⟩ := fetchTimes cut main host b p t g k
  refine ⟨fun seen => sample.mp seen.2.2.2.1,?_⟩
  intro doneAt
  have ea := Nat.lt_of_lt_of_le a.line.ended doneAt
  have eb := Nat.lt_of_lt_of_le b.line.ended doneAt
  exact ⟨write.mpr ea,read.mpr eb,out.mpr ea,sample.mpr doneAt,
    outputBeforeHost u fit h done a.row b.row f g⟩

#assert_proof_axioms outputBeforeHost
#assert_proof_axioms outputSends
#assert_proof_axioms outputStamps
#assert_proof_axioms outputRobust_iff
#assert_proof_axioms neverOutput
#print axioms outputBeforeHost
#print axioms neverOutput
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
