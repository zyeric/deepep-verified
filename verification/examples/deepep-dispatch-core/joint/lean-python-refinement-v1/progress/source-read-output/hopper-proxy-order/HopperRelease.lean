import CommVerify.Completion
import CommVerify.ProofAudit
import N9P1Archive

/-! A sensitivity analysis for an *extra* implementation contract. Numbers
are ordinal observations, not clocks shared by two GPUs. No numbering of
scoreboards, physical packet size or Hopper fence implementation is assumed.
The control value is acquired from this signal and the selected access is
after that acquire. Other lanes must establish that order separately. -/
namespace N9.HopperRelease

open CommVerify.Completion
open N9.P1.Archive

/-- Cover every consumed location of the fixed record, not just byte zero.
The final eight padding bytes are outside this claim. -/
abbrev Byte := Fin 568

structure Fragment where
  registered : Nat    -- visible to a putative outstanding-request tracker
  delivered : Nat     -- observable at the peer's memory ordering point
  tracked : Bool
  domain : Nat
  deriving DecidableEq

structure Publication where
  readDone : Nat
  waitReturn : Nat
  releaseCut : Nat
  flagVisible : Nat
  acquired : Nat
  consume : Nat
  domain : Nat
  bytes : Byte → Fragment

def Publication.basic (p : Publication) : Prop :=
  p.readDone ≤ p.waitReturn ∧ p.waitReturn < p.releaseCut ∧
  p.releaseCut ≤ p.flagVisible ∧ p.flagVisible ≤ p.acquired ∧ p.acquired < p.consume ∧
  ∀ b, (p.bytes b).registered ≤ (p.bytes b).delivered

/-- Hypothesis on the point at which the flag becomes visible. It need
not require a synchronous sender-side stall until remote delivery. -/
def Publication.fenceLaw (p : Publication) : Prop :=
  ∀ b, (p.bytes b).registered ≤ p.releaseCut →
    (p.bytes b).tracked = true → (p.bytes b).domain = p.domain →
    (p.bytes b).delivered ≤ p.flagVisible

/-- All bytes entered the tracked set before the cut. This does not
require destination arrival before the read-only wait returned. -/
def Publication.participates (p : Publication) : Prop :=
  ∀ b, (p.bytes b).registered ≤ p.releaseCut ∧
    (p.bytes b).tracked = true ∧ (p.bytes b).domain = p.domain

def Publication.ready (p : Publication) : Prop :=
  ∀ b, (p.bytes b).delivered ≤ p.flagVisible

theorem atFlag {p : Publication} (law : p.fenceLaw) (inSet : p.participates) :
    p.ready := by
  intro b
  obtain ⟨admitted,tracked,domain⟩ := inSet b
  exact law b admitted tracked domain

theorem atUse {p : Publication} (base : p.basic) (law : p.fenceLaw)
    (inSet : p.participates) (b : Byte) : (p.bytes b).delivered < p.consume := by
  have h := atFlag law inSet b
  obtain ⟨_,_,_,a,u,_⟩ := base
  omega

/-- Contrapositive gives the evidence needed to dismiss a timing
hypothesis. Later delivery alone does not identify the mechanism. -/
theorem miss {p : Publication} (law : p.fenceLaw) {b : Byte}
    (late : p.flagVisible < (p.bytes b).delivered) :
    p.releaseCut < (p.bytes b).registered ∨ (p.bytes b).tracked = false ∨
      (p.bytes b).domain ≠ p.domain := by
  by_cases h : (p.bytes b).registered ≤ p.releaseCut
  · by_cases t : (p.bytes b).tracked = true
    · exact .inr (.inr (fun eq => Nat.not_lt_of_ge (law b h t eq) late))
    · exact .inr (.inl (by simpa using t))
  · exact .inl (by omega)

def trial (f : Fragment) : Publication :=
  ⟨1,2,3,5,7,8,0,fun _ => f⟩

/-- Same externally sampled stamps and an on-time final read can hide a
payload which was late *at the flag*. This is an ordinal example, not a
legal PTX execution, a measured duration, or a claim about actual silicon. -/
def observations (p : Publication) :=
  (p.readDone,p.waitReturn,p.releaseCut,p.flagVisible,p.acquired,p.consume,
   decide ((p.bytes 0).delivered < p.consume))

theorem indistinguishable :
    ∃ a b : Publication, a.basic ∧ b.basic ∧ a.fenceLaw ∧ b.fenceLaw ∧
      a.participates ∧ a.ready ∧ a.waitReturn < (a.bytes 0).delivered ∧
      ¬ b.ready ∧ observations a = observations b := by
  refine ⟨trial ⟨2,4,true,0⟩, trial ⟨4,6,true,0⟩, ?_⟩
  simp [Publication.basic, Publication.fenceLaw, Publication.participates,
        Publication.ready, observations, trial]

/-- Move only one byte beyond the release contract, keeping the other
567 timely. A late registration, excluded operation, mismatched domain,
or non-ordering fence can each defeat this particular argument. -/
def oneLate (f : Fragment) : Publication :=
  {trial ⟨2,4,true,0⟩ with bytes := fun b => if b = 528 then f else ⟨2,4,true,0⟩}

theorem singleByte {f : Fragment} (admission : f.registered ≤ 9)
    (delivery : f.delivered = 9) :
    (oneLate f).basic ∧ (oneLate f).consume < ((oneLate f).bytes 528).delivered ∧
    ((oneLate f).fenceLaw ↔ ¬ (f.registered ≤ 3 ∧ f.tracked = true ∧ f.domain = 0)) ∧
    ((oneLate f).participates ↔ f.registered ≤ 3 ∧ f.tracked = true ∧ f.domain = 0) := by
  refine ⟨?_, ?_, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · simp [Publication.basic, oneLate, trial]
    intro b
    split <;> simp_all
  · simp [oneLate,trial,delivery]
  · rintro law ⟨a,b,c⟩
    have le := law 528 (by simpa [oneLate,trial] using a)
      (by simpa [oneLate] using b) (by simpa [oneLate,trial] using c)
    simp [oneLate,trial,delivery] at le
  · intro h b
    simp [oneLate,trial]
    split <;> simp_all
  · intro h
    simpa [oneLate,trial] using h 528
  · intro h b
    simp [oneLate,trial]
    split <;> simp_all

theorem alternatives :
    (oneLate ⟨4,9,true,0⟩).fenceLaw ∧ (oneLate ⟨2,9,false,0⟩).fenceLaw ∧
    (oneLate ⟨2,9,true,1⟩).fenceLaw ∧ (oneLate ⟨2,9,true,0⟩).participates ∧
    ¬ (oneLate ⟨2,9,true,0⟩).fenceLaw := by
  simp [ (singleByte (f := ⟨4,9,true,0⟩) (by decide) rfl).2.2.1,
         (singleByte (f := ⟨2,9,false,0⟩) (by decide) rfl).2.2.1,
         (singleByte (f := ⟨2,9,true,1⟩) (by decide) rfl).2.2.1,
         (singleByte (f := ⟨2,9,true,0⟩) (by decide) rfl).2.2.1,
         (singleByte (f := ⟨2,9,true,0⟩) (by decide) rfl).2.2.2 ]

/-- Archive binding for q4 and the first byte of its metadata. The read
observation of the outgoing group supplies no destination completion. -/
theorem bind_q4 :
    ∃ r, rows[4]? = some r ∧ r.issuer = 224 ∧ r.receiver = 480 ∧
    r.writer = 0 ∧ r.bytes = 576 ∧ r.metadataOffset = r.writer + 528 ∧
    (let g : GroupCopy := ⟨⟨r.issuer,4,r.shared,r.writer,r.bytes,none⟩,true,.read (some 4)⟩
     g.covers 224 .read = true ∧ g.covers 224 .full = false) := by
  exact ⟨rows[4], by decide +kernel⟩

#assert_proof_axioms atFlag
#assert_proof_axioms atUse
#assert_proof_axioms miss
#assert_proof_axioms indistinguishable
#assert_proof_axioms singleByte
#assert_proof_axioms alternatives
#assert_proof_axioms bind_q4
end N9.HopperRelease
