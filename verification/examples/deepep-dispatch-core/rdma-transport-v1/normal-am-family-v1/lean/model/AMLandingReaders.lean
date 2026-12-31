import AMGapControl
import W2OpenReads

/-! Classify all candidate targets at a landing overwrite. A metadata
inspection reads only the mask. Waiting is not a memory request.
The protected ticket guarantees the required reader clocks. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
open CommVerify.DeepEP.Normal (F)
open EveningC.Reuse (Access ReadsWord)
open EveningC.Reuse.Projection (Op earlierUsed)
open ForwardCredit (Use Need)
open _root_.W2.Open.Landing (Ever protectedAt)
open _root_.W2.Stream (Event Posting)
set_option maxRecDepth 65536
set_option maxHeartbeats 21000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {d c : D} {s : S} {q : Nat} {f : F} {z : Event p}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "priorWord" => reservedWord p d c s q f
local notation "nextWord" => reservedWord p d c s (q+4) f

def requestWord (d c : D) (s : S) (r : R) (q : Nat) (op : Use) (i : Nat) (f : F) :
    Event p :=
  .inl (d,.get c s r q op i f)

theorem landingRequest (r : R) (op : Use) (i : Nat) :
    (sch).access (requestWord p d c s r q op i f) = .read ↔
      Access (v.channel c) d s r q op i ∧ ReadsWord op f := by
  change _root_.W2.Open.Landing.access v d (.get c s r q op i f) = .read ↔ _
  rw [_root_.W2.Open.Landing.access]
  split
  · rename_i hit
    exact ⟨fun _ => hit,fun _ => rfl⟩
  rename_i no
  exact ⟨fun bad => (by cases bad),fun h => (no h).elim⟩

theorem landingSource (rd : (sch).access z = .read)
    (eq : (sch).fromWrite z = priorWord) :
    ∃ r op i, Access (v.channel c) d s r q op i ∧ ReadsWord op f ∧
      z = requestWord p d c s r q op i f := by
  rcases z with ⟨a,action⟩|rest
  · cases action with
    | port => contradiction
    | put ch src k g =>
      change _root_.W2.Open.Landing.access v a (.put ch src k g) = .read at rd
      rw [_root_.W2.Open.Landing.access] at rd
      split at rd <;> contradiction
    | get ch src r k op i g =>
      have cell : (a,Op.put ch src k g) = (d,Op.put c s q f) := Sum.inl.inj eq
      obtain ⟨dom,same⟩ := Prod.mk.inj cell
      obtain ⟨chan,source,num,field⟩ := Op.put.inj same
      subst a ch src k g
      have hit := (landingRequest u cold p (d := d) (c := c) (s := s)
        (q := q) (f := f) r op i).mp rd
      exact ⟨r,op,i,hit.1,hit.2,rfl⟩
  cases eq

theorem midLanding_iff (later : Ever v d c s (q+4)) :
    MidRead sch priorWord nextWord z ↔
      ∃ r op i, Access (v.channel c) d s r q op i ∧ ReadsWord op f ∧
        z = requestWord p d c s r q op i f := by
  have step := (nextLanding u cold p d c s q (q+4) f).mpr ⟨rfl,later⟩
  rw [step.source (_root_.W2.Stream.spans u.bytes cold p)]
  constructor
  · exact fun h => landingSource u cold p h.1 h.2
  rintro ⟨r,op,i,act,word,rfl⟩
  exact ⟨(landingRequest u cold p r op i).mpr ⟨act,word⟩,rfl⟩

abbrev ReaderKey (B : Launch) (d c : D) (s : S) (q : Nat) (f : F) :=
  {key : R × Use // Need (CreditBridge.spec (B.slice c) c d s) key.1 q key.2 ∧
    ReadsWord key.2 f}

theorem readerDemand {r : R} {op : Use} {i : Nat}
    (act : Access (v.channel c) d s r q op i) (word : ReadsWord op f) :
    Need (CreditBridge.spec (B.slice c) c d s) r q op := by
  cases act with
  | inspect => exact True.intro
  | copy ev => exact (copyStep ev).1
  | wait => exact (word.request rfl).elim

include cold in
theorem readerClock (later : Ever v d c s (q+4)) (key : ReaderKey B d c s q f) :
    ∃ i, Access (v.channel c) d s key.val.1 q key.val.2 i := by
  obtain ⟨n,t,k,pack⟩ := later
  obtain ⟨i,act,_⟩ := (protectedAt cold pack (by omega : q < q+4)
    (by omega) key.val.1 key.val.2).mp key.property.1
  exact ⟨i,act⟩

include cold in
theorem routedReader (later : Ever v d c s (q+4)) :
    ∃ r, Need (CreditBridge.spec (B.slice c) c d s) r q .copy := by
  obtain ⟨_,pack⟩ := later
  obtain ⟨r,op,i,act,_,word⟩ := earlierUsed cold pack (by omega : q < q+4)
    (by omega) .domain
  have need0 := readerDemand act word
  rcases word with rfl|⟨_,bad⟩
  · exact ⟨r,need0⟩
  cases bad

#assert_proof_axioms landingRequest
#assert_proof_axioms landingSource
#assert_proof_axioms midLanding_iff
#assert_proof_axioms readerDemand
#assert_proof_axioms readerClock
#assert_proof_axioms routedReader
#print axioms midLanding_iff
#print axioms routedReader
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
