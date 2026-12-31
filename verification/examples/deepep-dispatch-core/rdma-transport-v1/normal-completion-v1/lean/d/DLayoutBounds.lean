import DLayoutPlan

/-!
The static part of the existing Q.Sample check.  For a four-slot queue
with the launch's counts, targets and offsets, the exact two-channel
arithmetic gate is the last source's final one-past row times 96 < 2^32.
This is a condition for this model's Q.small, not a device allocation or
pointer proof.  Stops, scans, report marks, grants and credit remain the
history provider's obligations.
-/
namespace Q1.Progress.Output.DLayout
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {B : Launch} {d c : D} {r : R} {ch : D → Chain.Channel}

def Fits (B : Launch) (d : D) (r : R) : Prop :=
  (keys B d r).length * 96 < 4294967296

theorem fits_iff (B : Launch) (d : D) (r : R) :
    Fits B d r ↔ (keys B d r).length ≤ 44739242 := by
  unfold Fits
  omega

theorem short (B : Launch) (limit : B.length 0 + B.length 1 ≤ 44739242) (d : D) (r : R) :
    Fits B d r := by
  have size (s : S) : (sourceKeys B d r s).length ≤ B.length s := by
    rw [sourceKeys,List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  rw [fits_iff,keys,List.length_append]
  exact Nat.le_trans (Nat.add_le_add (size 0) (size 1)) limit

theorem finalStop (B : Launch) (d : D) (r : R) :
    Output.base B d r 1 1 + (B.slice 1).rowCount d r 1 = (keys B d r).length := by
  rw [Output.base,keys,List.length_append,countSource B d r 1]
  simp [Launch.words,N9.ForwarderBatch.decodePrefix,Input.encode] <;> omega

theorem Channels.fits (h : Channels B d ch) (r : R) : Fits B d r := by
  have last : (((ch 1).queue r).base 1 + (((ch 1).queue r).targets 1).length)*96 <
      4294967296 := ((((h.valid 1).route r).sample.2.1).2.2 1).2
  rw [h.base,h.width,finalStop] at last
  exact last

theorem metadata_seed (B : Launch) (d c : D) (r : R) (s : S) :
    (metadata B d c r).seed s = Output.base B d r s c := by
  simp only [Q.Prefix.seed,metadata,Output.base]
  apply congrArg (Nat.add _)
  unfold Q.Prefix.decode N9.ForwarderBatch.decodePrefix
  omega

theorem extent (B : Launch) (d c : D) (r : R) (s : S) :
    Output.base B d r s c + (B.slice c).rowCount d r s ≤ (keys B d r).length := by
  rcases two c with rfl | rfl <;> rcases two s with rfl | rfl <;>
    simp [Output.base,keys,countSource,Launch.words,N9.ForwarderBatch.decodePrefix,Input.encode] <;>
    omega

theorem separated (B : Launch) (d c : D) (r : R) :
    Output.base B d r 0 c + (B.slice c).rowCount d r 0 ≤ Output.base B d r 1 c := by
  rcases two c with rfl | rfl <;>
    simp [Output.base,countSource,Launch.words,N9.ForwarderBatch.decodePrefix,Input.encode] <;>
    omega

theorem limits (fit : Fits B d r) (c : D) (s : S) :
    -(2^31 : Int) < (metadata B d c r).finish s ∧
    (metadata B d c r).finish s ≤ (metadata B d c r).start s ∧
    (metadata B d c r).start s < 0 ∧
    Q.Prefix.decode ((metadata B d c r).finish s) =
      Q.Prefix.decode ((metadata B d c r).start s) + (B.slice c).rowCount d r s := by
  have total := (fits_iff B d r).mp fit
  have len : (B.slice 0).rowCount d r s + (B.slice 1).rowCount d r s ≤ 44739242 := by
    rw [← countSource]
    rw [keys,List.length_append] at total
    rcases two s with rfl | rfl <;> omega
  rcases two c with rfl | rfl <;>
    simp [metadata,Launch.words,Input.encode,Q.Prefix.decode] <;> omega

/-- `src`, stop times and scan boundaries stay completely arbitrary here.
Their dynamic consistency does not enter this calculation. -/
structure Frame (B : Launch) (d c : D) (r : R) (q : Q) : Prop where
  slots : q.capacity = 4
  count : q.n = (B.slice c).rows d r
  targets : ∀ s, q.targets s = Chain.selected (Bridge.packets B d c) r s
  start : ∀ s, q.base s = Output.base B d r s c

theorem frameOfRecord (B : Launch) (d c : D) (r : R)
    (tags : List D) (stops tails : List Nat) (rows : List (List Nat))
    (count : tags.length = (B.slice c).rows d r) :
    let p := metadata B d c r
    let b := Q.make tags.length 4 (Chain.selected (Bridge.packets B d c) r) p.seed p
      tags stops tails rows
    Frame B d c r b.q :=
  ⟨rfl,count,fun _ => rfl,metadata_seed B d c r⟩

theorem Channels.frame (h : Channels B d ch) (c : D) (r : R)
    (cap : ((ch c).queue r).capacity = 4) : Frame B d c r ((ch c).queue r) :=
  ⟨cap,h.length c r,h.targets c r,h.base c r⟩

namespace Frame
variable {q : Q} (f : Frame B d c r q)
include f

theorem width (s : S) : (q.targets s).length = (B.slice c).rowCount d r s := by
  rw [f.targets]
  simp [Chain.selected,Bridge.packets,List.filter_map,Function.comp_def,Input.rowCount]

theorem order (s : S) : (q.targets s).Pairwise (· < ·) := by
  have stream : (Bridge.packets B d c s).Pairwise (fun p t => p.token < t.token) := by
    unfold Bridge.packets
    dsimp only
    rw [List.pairwise_map]
    exact ((B.slice c).ordered d s).imp (fun lt => Nat.add_lt_add_left lt _)
  rw [f.targets,Chain.selected,List.pairwise_map]
  exact stream.filter _

theorem separate : q.base 0 + (q.targets 0).length ≤ q.base 1 := by
  rw [f.start,f.width,f.start]
  exact separated B d c r

theorem starts (fit : Fits B d r) : (metadata B d c r).matchesQ q := by
  intro s
  obtain ⟨lo,order,hi,eq⟩ := limits fit c s
  exact ⟨⟨Int.le_of_lt lo,order,hi⟩,(metadata_seed B d c r s).trans (f.start s).symm,
    by rw [f.width]; exact eq⟩

theorem small (fit : Fits B d r) : Q.small (metadata B d c r) q := by
  refine ⟨?_,?_,fun s => ⟨(limits fit c s).1,?_⟩⟩
  · have len := (fits_iff B d r).mp fit
    rw [sizeEq] at len
    rw [f.count,f.slots]
    rcases two c with rfl | rfl <;> omega
  · rw [f.slots]
    decide
  · rw [f.start,f.width]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 96 (extent B d c r s)) fit

end Frame

theorem static_iff {q : D → Q} (f : ∀ c, Frame B d c r (q c)) :
    Fits B d r ↔ ∀ c,
      (metadata B d c r).matchesQ (q c) ∧ Q.small (metadata B d c r) (q c) ∧
      (∀ s, ((q c).targets s).Pairwise (· < ·)) ∧
      (q c).base 0 + ((q c).targets 0).length ≤ (q c).base 1 := by
  constructor
  · exact fun fit c => ⟨(f c).starts fit,(f c).small fit,(f c).order,(f c).separate⟩
  · intro ok
    have last := ((ok 1).2.1.2.2 1).2
    rw [(f 1).start,(f 1).width,finalStop] at last
    exact last

#assert_proof_axioms fits_iff
#assert_proof_axioms short
#assert_proof_axioms finalStop
#assert_proof_axioms Channels.fits
#assert_proof_axioms metadata_seed
#assert_proof_axioms extent
#assert_proof_axioms separated
#assert_proof_axioms limits
#assert_proof_axioms frameOfRecord
#assert_proof_axioms Channels.frame
#assert_proof_axioms Frame.width
#assert_proof_axioms Frame.order
#assert_proof_axioms Frame.separate
#assert_proof_axioms Frame.starts
#assert_proof_axioms Frame.small
#assert_proof_axioms static_iff
#print axioms Channels.fits
#print axioms frameOfRecord
#print axioms static_iff
end Q1.Progress.Output.DLayout
