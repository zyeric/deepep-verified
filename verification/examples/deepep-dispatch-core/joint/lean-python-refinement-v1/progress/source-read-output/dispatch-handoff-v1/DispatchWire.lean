import Batch
import SenderComposition

/-! Transfer the values read by the four-slot receiver into the
sender/transport model's source-indexed placement. -/
namespace N9.Handoff
open JointReceiver
open N9.ReceiverClosure N9.ReceiverLanes N9.Reference N9.Batching

-- Bytes [0,528) are opaque, including the four FP32 scales. Each
-- signed index has already been narrowed by the sender to 32 bits.
structure Source where
  payload : Fin 2 → Nat → Nat → Fin 256
  index : Fin 2 → Nat → Nat → Fin 4294967296
  weight : Fin 2 → Nat → Nat → Fin 4294967296

abbrev Packet := Nat → Nat
def byteAt (v i : Nat) := v / (256 ^ i) % 256

def word (bytes : Packet) (atByte : Nat) :=
  bytes atByte + 256 * bytes (atByte+1) +
  65536 * bytes (atByte+2) + 16777216 * bytes (atByte+3)

def encode (src : Source) (img : Image) (b : Nat) : Nat :=
  if b < 528 then (src.payload img.source img.token b).val
  else if b < 532 then byteAt img.source.val (b-528)
  else if b < 536 then byteAt img.mask (b-532)
  else if b < 552 then byteAt (src.index img.source img.token ((b-536)/4)).val ((b-536)%4)
  else if b < 568 then byteAt (src.weight img.source img.token ((b-552)/4)).val ((b-552)%4)
  else 0

theorem bounded (src : Source) (img : Image) (b : Nat) : encode src img b < 256 := by
  unfold encode byteAt
  split
  · exact Fin.isLt _
  repeat' first | split | omega

theorem unpack (v : Nat) (limit : v < 4294967296) :
    byteAt v 0 + 256 * byteAt v 1 + 65536 * byteAt v 2 + 16777216 * byteAt v 3 = v := by
  simp [byteAt, Nat.pow_succ]
  omega

theorem sourceTag (src : Source) (img : Image) :
    word (encode src img) 528 = img.source.val := by
  change byteAt img.source.val 0 + 256 * byteAt img.source.val 1 +
    65536 * byteAt img.source.val 2 + 16777216 * byteAt img.source.val 3 = _
  exact unpack _ (by omega)

theorem indexWord (src : Source) (img : Image) (k : Nat) (lt : k < 4) :
    word (encode src img) (536 + 4*k) = (src.index img.source img.token k).val := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    exact unpack _ (Fin.isLt (src.index _ _ _))

-- Local range [rank, rank+1) and nonnegative local indices. The
-- UINT32_MAX word used for -1 is never equal to a rank below 16.
structure Row where
  base : Fin 536 → Nat
  index : Fin 4 → Int
  weight : Fin 4 → Nat

def convert (rank : Nat) (bytes : Packet) : Row where
  base i := bytes i.val
  index k := if word bytes (536+4*k.val) = rank then 0 else -1
  weight k := if word bytes (536+4*k.val) = rank then word bytes (552+4*k.val) else 0

def expected (src : Source) (rank : Nat) (img : Image) : Row where
  base i := if i.val < 528 then (src.payload img.source img.token i.val).val
            else if i.val < 532 then byteAt img.source.val (i.val-528)
            else byteAt img.mask (i.val-532)
  index k := if (src.index img.source img.token k.val).val = rank then 0 else -1
  weight k := if (src.index img.source img.token k.val).val = rank then
      (src.weight img.source img.token k.val).val else 0

theorem weightWord (src : Source) (img : Image) (k : Nat) (lt : k < 4) :
    word (encode src img) (552 + 4*k) = (src.weight img.source img.token k).val := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    exact unpack _ (Fin.isLt (src.weight _ _ _))

theorem converted (src : Source) (rank : Nat) (img : Image) :
    convert rank (encode src img) = expected src rank img := by
  unfold convert expected
  congr 1
  · funext i
    simp [encode,i.isLt]
  · funext k; rw [indexWord _ _ _ k.isLt]
  · funext k; rw [indexWord _ _ _ k.isLt,weightWord _ _ _ k.isLt]

-- Reconstruction only reads each byte from a participating lane.
def owner (b : ReceiverLanes.Byte) : ReceiverLanes.Lane :=
  if b.val < 536 then 0 else ⟨(b.val-536)%16 / 4, by omega⟩

theorem present (b : ReceiverLanes.Byte) : Accessed (owner b) b := by
  unfold Accessed owner
  split
  · rename_i lt
    by_cases h : b.val < 528
    · exact .inl ⟨h,rfl⟩
    · exact .inr (.inl ⟨by omega,lt⟩)
  · exact .inr (.inr ⟨by omega,rfl⟩)

def packet (x : Observation) (d : Run) (q b : Nat) : Nat :=
  if h : b < 568 then x.readValue ((d.event q).read (owner ⟨b,h⟩) ⟨b,h⟩) else 0

def Supplied (src : Source) (d : Run) (images : List Image) :=
  ∀ q img, images[q]? = some img → ∀ b : ReceiverLanes.Byte,
    d.value q (widen b) = encode src img b.val

theorem capture {src : Source} {d : Run} {x : Observation} {images : List Image}
    (ok : ∀ q, q < d.used → Correct x d q) (supply : Supplied src d images)
    (size : images.length = d.used) {q : Nat} {img : Image} (atQ : images[q]? = some img) :
    packet x d q = encode src img ∧
    ∀ l (b : ReceiverLanes.Byte), 528 ≤ b.val → b.val < 536 →
      x.readValue ((d.event q).read l b) = encode src img b.val := by
  have live : q < d.used := by
    rw [← size]; exact List.getElem?_eq_some_iff.mp atQ |>.choose
  constructor
  · funext b
    unfold packet
    split
    · rename_i h
      exact ((ok q live _ _ (present ⟨b,h⟩)).2.1).trans (supply _ _ atQ _)
    · simp [encode, show ¬ b < 528 by omega, show ¬ b < 532 by omega,
        show ¬ b < 536 by omega,show ¬ b < 552 by omega,show ¬ b < 568 by omega]
  · intro l b lo hi
    exact ((ok q live l b (.inr (.inl ⟨lo,hi⟩))).2.1).trans (supply _ _ atQ _)

#assert_proof_axioms capture
#assert_proof_axioms converted
#assert_proof_axioms sourceTag
end N9.Handoff
