import O1Layout
import ODHeadGrid

/-!
A non-cached snapshot from the two original senders and their common
forwarder at a destination domain. Only bit 31 of each int is used.
Lengths are the sender tensor shapes. No stored prefix, channel boundary,
ticket number, original token index list or launch enters this projection.
-/
namespace Q1.Progress.Output.ReceiveKey.Bit
open Q1.OccurrenceDelivery.ByteView (Byte le32 le32_lt)
open Q1.OccurrenceDelivery.HeadGrid (senderOffset readerOffset word)
open N9.ForwarderBatch (RecordImage)
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000

def nonnegative (buf : Nat → Byte) (off : Nat) : Bool :=
  decide ((buf (off+3)).val < 128)

theorem sign_iff (buf : Nat → Byte) (off : Nat) :
    nonnegative buf off = true ↔ 0 ≤ word buf off := by
  have range := le32_lt buf off
  unfold nonnegative word
  rw [decide_eq_true_eq]
  unfold le32 at *
  dsimp only
  split <;> omega

structure Tables where
  length : S → Nat
  sender : S → Nat → Byte
  reader : Nat → Byte

def Tables.issued (a : Tables) (d : D) (s : S) : List Nat :=
  (List.range (a.length s)).filter fun t => nonnegative (a.sender s) (senderOffset d 0 t)

def Tables.firstPacket (a : Tables) (d : D) (s : S) :=
  if s = 0 then 0 else (a.issued d 0).length

def Tables.sees (a : Tables) (d : D) (r : R) (s : S) (q : Nat) :=
  nonnegative a.reader (readerOffset r (a.firstPacket d s) q)

/-- Indexing a previously selected token in issued gives its position
across the concatenation of the two channel ranges. -/
def Tables.selected (a : Tables) (d : D) (r : R) (s : S) :=
  let xs := a.issued d s
  (xs.filter (fun t => a.sees d r s (xs.idxOf t))).map fun t => (s,t)

def Tables.rows (a : Tables) (d : D) (r : R) :=
  a.selected d r 0 ++ a.selected d r 1

def packetStart (B : Launch) (d : D) (s : S) :=
  if s = 0 then 0 else (B.packets d 0).length

structure Signs (a : Tables) (B : Launch) (d : D) (r : R) : Prop where
  lengths : a.length = B.length
  sender : ∀ s t, t < B.length s →
    nonnegative (a.sender s) (senderOffset d 0 t) = ((B.mask s d t).val != 0)
  reader : ∀ s q (p : RecordImage), (B.packets d s)[q]? = some p →
    nonnegative a.reader (readerOffset r (packetStart B d s) q) = p.mask.testBit r.val

variable {a : Tables} {B : Launch} {d : D} {r : R}

def sent (B : Launch) (d : D) (s : S) : List Nat :=
  (List.range (B.length s)).filter (fun t => (B.mask s d t).val != 0)

theorem Signs.issued (h : Signs a B d r) (s : S) : a.issued d s = sent B d s := by
  rw [Tables.issued,h.lengths,sent]
  apply List.filter_congr
  intro t ht
  exact h.sender s t (List.mem_range.mp ht)

theorem sentSize (B : Launch) (d : D) (s : S) :
    (sent B d s).length = (B.packets d s).length := by
  rw [Launch.packets,List.length_map]
  rfl

theorem Signs.firstPacket (h : Signs a B d r) (s : S) :
    a.firstPacket d s = packetStart B d s := by
  rw [Tables.firstPacket,h.issued,sentSize]
  rfl

theorem Signs.selected (h : Signs a B d r) (s : S) :
    a.selected d r s = sourceKeys B d r s := by
  have included :
      (sent B d s).filter (fun t => a.sees d r s ((sent B d s).idxOf t)) =
      (sent B d s).filter (fun t => (B.mask s d t).val.testBit r.val) := by
    apply List.filter_congr
    intro t ht
    have found : (sent B d s)[(sent B d s).idxOf t]? = some t := by
      have lt := List.idxOf_lt_length_of_mem ht
      rw [List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
    have read : (B.packets d s)[(sent B d s).idxOf t]? =
        some ⟨s,t,(B.mask s d t).val⟩ := by
      rw [Launch.packets,List.getElem?_map]
      unfold sent at found ⊢
      rw [found]
      rfl
    rw [Tables.sees,h.firstPacket,h.reader _ _ _ read]
  unfold Tables.selected
  rw [h.issued]
  dsimp only
  rw [included,sent,List.filter_filter,sourceKeys]
  apply congrArg (List.map (fun t => (s,t)))
  apply List.filter_congr
  intro t _
  by_cases zero : (B.mask s d t).val = 0 <;> simp [zero]

theorem Signs.rows (h : Signs a B d r) : a.rows d r = keys B d r := by
  rw [Tables.rows,h.selected,h.selected,keys]

#assert_proof_axioms sign_iff
#assert_proof_axioms Signs.issued
#assert_proof_axioms Signs.selected
#assert_proof_axioms Signs.rows
end Q1.Progress.Output.ReceiveKey.Bit
