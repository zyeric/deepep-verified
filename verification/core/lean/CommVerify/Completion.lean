namespace CommVerify.Completion

/-- Store one binding without changing other keys. -/
def bind {α : Type u} [DecidableEq α] {β : Type v}
    (map : α → β) (key : α) (value : β) : α → β :=
  fun atKey => if atKey = key then value else map atKey

@[simp] theorem bind_same {α : Type u} [DecidableEq α] {β : Type v}
    (map : α → β) (key : α) (value : β) : bind map key value key = value := by
  simp [bind]

@[simp] theorem bind_other {α : Type u} [DecidableEq α] {β : Type v}
    (map : α → β) (key atKey : α) (value : β) (h : atKey ≠ key) :
    bind map key value atKey = map atKey := by
  simp [bind, h]

/-- Physical record address for a circular allocation. A generation is the quotient,
while the remainder selects the storage slot. Addresses are offsets in disjoint windows. -/
def slotAddress (base stride capacity position : Nat) : Nat :=
  base + stride * (position % capacity)

/-- Each operation has an immutable issue identity and footprint. -/
structure Copy where
  owner : Nat
  ordinal : Nat
  source : Nat
  destination : Nat
  bytes : Nat
  barrier : Option Nat := none
  deriving DecidableEq, Repr

/-- A group wait can name reads alone or reads plus destination writes. -/
inductive WaitMode where
  | read | full
  deriving DecidableEq, Repr

/-- Indivisible-record effect abstraction for a single producer copy. A destination write
contains the value already captured by the source read. -/
inductive BulkEffect where
  | pending
  | read (value : Option Nat)
  | written (value : Option Nat)
  deriving DecidableEq, Repr

def BulkEffect.done (effect : BulkEffect) : WaitMode → Bool
  | .read => match effect with | .pending => false | _ => true
  | .full => match effect with | .written _ => true | _ => false

theorem BulkEffect.full_read {effect : BulkEffect} (h : effect.done .full = true) :
    effect.done .read = true := by
  cases effect <;> simp_all [done]

structure GroupCopy where
  copy : Copy
  committed : Bool := false
  effects : BulkEffect := .pending
  deriving DecidableEq, Repr

/-- `wait_group 0` only covers groups committed by its issuer. Both wait variants cover
this one group at the corresponding effect boundary. Empty-set waits are handled by
the caller: no observation of an uncommitted operation follows from an empty wait. -/
def GroupCopy.covers (job : GroupCopy) (issuer : Nat) (mode : WaitMode) : Bool :=
  (job.copy.owner == issuer) && job.committed && job.effects.done mode

/-- With capacity two, any strictly older operation reusing this slot is at least two
positions earlier. A successful current-or-stale credit observation protects every one. -/
theorem old_slot_credited {p q returned : Nat} (older : q < p)
    (sameSlot : q % 2 = p % 2) (window : p < returned + 2) : q < returned := by
  omega

/-- Word offsets of the four independent u32 fields in a 16-byte transfer. -/
inductive Field where
  | first | second | third | fourth
  deriving DecidableEq, Repr

def Field.offset : Field → Nat
  | .first => 0 | .second => 4 | .third => 8 | .fourth => 12

theorem Field.offset_injective {a b : Field} (h : a.offset = b.offset) : a = b := by
  cases a <;> cases b <;> simp_all [offset]

abbrev RecordTag := Option Nat

/-- There is an outer presence bit for a completed read, because the read result
itself can be an uninitialized word in a faulty projected execution. -/
structure FieldCopy where
  copy : Copy
  phase : Nat
  captured : Field → Option RecordTag := fun _ => none
  written : Field → Bool := fun _ => false
  notified : Bool := false

def FieldCopy.allWritten (job : FieldCopy) : Bool :=
  job.written .first && job.written .second && job.written .third && job.written .fourth

theorem FieldCopy.written_of_all {job : FieldCopy} (h : job.allWritten = true) (field : Field) :
    job.written field = true := by
  simp [allWritten, Bool.and_eq_true] at h
  cases field with
  | first => exact h.1.1.1
  | second => exact h.1.1.2
  | third => exact h.1.2
  | fourth => exact h.2

/-- Single-arrival mbarrier. Byte contributions can precede the arrival. Equality
with a present arrival expectation is a signed transaction-count zero test. -/
structure Barrier where
  address : Nat
  generation : Nat := 0
  expected : Option Nat := none
  completed : Nat := 0
  deriving DecidableEq, Repr

def Barrier.arrive (b : Barrier) (address bytes : Nat) : Option Barrier :=
  if address = b.address ∧ b.expected = none then some { b with expected := some bytes } else none

/-- The notification covers the actual immutable descriptor. A 16-byte bulk
operation contributes all 16 bytes in one notification after the four writes. -/
def Barrier.accepts (b : Barrier) (job : FieldCopy) : Bool :=
  decide (job.copy.barrier = some b.address ∧ job.phase = b.generation ∧ job.notified = false) &&
    job.allWritten

def Barrier.contribute (b : Barrier) (job : FieldCopy) : Barrier :=
  { b with completed := b.completed + job.copy.bytes }

def Barrier.resolve (b : Barrier) : Option Barrier :=
  if b.expected = some b.completed then
    some { address := b.address, generation := b.generation + 1 }
  else none

/-- The parity operand selects the current incomplete phase or the immediately
previous completed phase. A successful inspection returns that previous generation. -/
def Barrier.observe (b : Barrier) (address parity : Nat) : Option Nat :=
  if address = b.address ∧ 0 < b.generation ∧ parity < 2 ∧ b.generation % 2 ≠ parity then
    some (b.generation - 1)
  else none

theorem Barrier.observes_current_job {b : Barrier} {address position observed : Nat}
    (lower : position ≤ b.generation) (upper : b.generation ≤ position + 1)
    (found : b.observe address (position % 2) = some observed) :
    b.generation = position + 1 ∧ observed = position := by
  unfold observe at found
  split at found
  · rename_i h
    simp at found
    obtain ⟨_, _, _, parity⟩ := h
    omega
  · simp at found

end CommVerify.Completion
