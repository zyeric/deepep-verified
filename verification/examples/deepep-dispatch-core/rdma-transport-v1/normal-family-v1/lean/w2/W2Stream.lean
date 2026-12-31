import W2Planes
import W2OpenJoint

/-! One event space, two destination domains. This witness covers live
landing words, private staging, peer deposits, tile and output snapshots.
A prefix is a restriction of this same graph, including its edge fields. -/
namespace W2.Stream
open Q1.Progress Q1.Progress.Output
open CommVerify.DeepEP.Normal (F Use XWord Q)
open EveningC.SerialCut
open CommVerify.EventGraph (Execution Consistent Program)
open W2.Open (Intervals)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {B : Launch} {v : Pair.Trace B} {n m : Nat}
  (a : ∀ d, Direct.Bytes B d) (cold : v.state 0 = Pair.initial B) (p : Posting v)

abbrev Event (p : Posting v) :=
  Open.Joint.Index ⊕ ((Issue v × F) ⊕ (Issue v × F)) ⊕
    ((p.Written × F) ⊕ (Ended v × Use)) ⊕
    ((Ended v × XWord) ⊕ (Ended v × XWord)) ⊕ ((Ended v × F) ⊕ (Ended v × F))

abbrev Place :=
  Open.Joint.Place ⊕ (Owner × F) ⊕ (Owner × Nat × F) ⊕ (Owner × XWord) ⊕ ((D × R × Nat) × F)

noncomputable def trace (cold : v.state 0 = Pair.initial B) (p : Posting v) :
    Schedule (Event p) Place :=
  combine (Open.Joint.both v a) (combine (buffer a v).ops
    (combine (peers a cold p).ops (combine (tiles a v).ops (outputs a v).ops)))

theorem spans : Intervals (trace a cold p) :=
  pair (Open.Joint.productIntervals (f := fun d => Open.Landing.graph v (a d))
    (fun d => (Open.Landing.projects cold (a d)).limit))
    (pair (buffer a v).spans (pair (peers a cold p).spans
      (pair (tiles a v).spans (outputs a v).spans)))

local notation "t" => trace a cold p
noncomputable def prefixAt (n : Nat) : Program (Event p) Place Nat :=
  Mask.program (program t) (byCut t n)
noncomputable def history (n : Nat) : Execution (Event p) Nat :=
  Mask.execution (execution t) (byCut t n)

theorem allCuts :
    Mask.Family (Mask.program (program t) (active t))
      (Mask.execution (execution t) (active t)) (date t) (byCut t) ∧
    (∀ n, Consistent (prefixAt a cold p n) (history a cold p n)) ∧
    ∀ m n, m ≤ n → Mask.program (prefixAt a cold p n) (byCut t m) = prefixAt a cold p m ∧
      Mask.execution (history a cold p n) (byCut t m) = history a cold p m := by
  have ints := spans a cold p
  exact ⟨family ints,restriction ints,fun m n le => Mask.nested _ _
    ((family ints).grows m n le)⟩

def pack (i : Issue v) (f : F) : Event p :=
  .inl (i.d,.put i.item.point.channel i.item.source i.item.ticket f)
def load (i : Issue v) (f : F) : Event p :=
  .inl (i.d,.get i.item.point.channel i.item.source i.r i.item.ticket .copy i.start f)
def fill (i : Issue v) (f : F) : Event p := .inr (.inl (.inl (i,f)))
def pull (i : Issue v) (f : F) : Event p := .inr (.inl (.inr (i,f)))
def deposit (i : p.Written) (f : F) : Event p := .inr (.inr (.inl (.inl (i,f))))
def take (e : Ended v) (u : Use) : Event p := .inr (.inr (.inl (.inr (e,u))))
def store (e : Ended v) (w : XWord) : Event p := .inr (.inr (.inr (.inl (.inl (e,w)))))
def stage (e : Ended v) (w : XWord) : Event p := .inr (.inr (.inr (.inl (.inr (e,w)))))
def emit (e : Ended v) (f : F) : Event p := .inr (.inr (.inr (.inr (.inl (e,f)))))
def fetch (e : Ended v) (f : F) : Event p := .inr (.inr (.inr (.inr (.inr (e,f)))))

theorem reading {r : Event p} (rd : (t).access r = .read) :
    (prefixAt a cold p n).access r = .read ↔ ((t).time r).1 < 2*n := by
  rw [prefixAt,Mask.rd]
  exact ⟨fun x => x.1.2,fun h => ⟨⟨by unfold active; rw [rd]; decide,h⟩,rd⟩⟩

theorem writing {w : Event p} (wr : (t).access w = .write) :
    (prefixAt a cold p n).access w = .write ↔ ((t).time w).1 < 2*n := by
  rw [prefixAt,Mask.wr]
  exact ⟨fun x => x.1.2,fun h => ⟨⟨by unfold active; rw [wr]; decide,h⟩,wr⟩⟩

theorem loadActive (i : Issue v) (f : F) : (t).access (load p i f) = .read := by
  have use : EveningC.Reuse.Access (v.channel i.item.point.channel) i.d i.item.source
      i.r i.item.ticket .copy i.start ∧ EveningC.Reuse.ReadsWord .copy f :=
    ⟨.copy i.action.event,.inl rfl⟩
  change Open.Landing.access v i.d (.get i.item.point.channel i.item.source i.r i.item.ticket .copy i.start f) = .read
  rw [Open.Landing.access,ite_eq_left use]

theorem loadData (i : Issue v) (f : F) : (t).value (pack p i f) = i.word a f := by
  have act : EveningC.Reuse.Access (v.channel i.item.point.channel) i.d i.item.source
      i.r i.item.ticket .copy i.start := .copy i.action.event
  have field : EveningC.Reuse.ReadsWord .copy f := .inl rfl
  obtain ⟨u,j,res,_⟩ := act.reservation cold field.request (Nat.lt_succ_self _)
  have eq := ticketUnique res.member i.member (res.ticket.trans i.locate.symm)
  subst u
  exact Open.Landing.payload (a i.d) res f

theorem live (i : Issue v) (f : F) :
    ((prefixAt a cold p n).access (load p i f) = .read ↔ i.start < n) ∧
    ((prefixAt a cold p n).access (fill p i f) = .write ↔ i.start < n) ∧
    ((prefixAt a cold p n).access (pull p i f) = .read ↔ i.start < n) := by
  rw [reading a cold p (loadActive a cold p i f),writing a cold p (w := fill p i f) rfl,
    reading a cold p (r := pull p i f) rfl]
  have iffTime : 2*i.start < 2*n ↔ i.start < n := by omega
  exact ⟨iffTime,iffTime,iffTime⟩

theorem posted (x : p.Written) (f : F) :
    (prefixAt a cold p n).access (deposit p x f) = .write ↔ p.tick x.val < n := by
  rw [writing a cold p (w := deposit p x f) rfl]
  change 2*p.tick x.val < 2*n ↔ _
  omega

theorem receiver (e : Ended v) (u : Use) (w : XWord) (f : F) :
    ((prefixAt a cold p n).access (take p e u) = .read ↔ e.last < n) ∧
    ((prefixAt a cold p n).access (store p e w) = .write ↔ e.last < n) ∧
    ((prefixAt a cold p n).access (stage p e w) = .read ↔ e.last < n) ∧
    ((prefixAt a cold p n).access (emit p e f) = .write ↔ e.last < n) ∧
    ((prefixAt a cold p n).access (fetch p e f) = .read ↔ e.last < n) := by
  rw [reading a cold p (r := take p e u) rfl,writing a cold p (w := store p e w) rfl,
    reading a cold p (r := stage p e w) rfl,writing a cold p (w := emit p e f) rfl,
    reading a cold p (r := fetch p e f) rfl]
  have iffTime : 2*e.last < 2*n ↔ e.last < n := by omega
  exact ⟨iffTime,iffTime,iffTime,iffTime,iffTime⟩

#assert_proof_axioms spans
#assert_proof_axioms allCuts
#assert_proof_axioms loadData
#assert_proof_axioms live
#assert_proof_axioms posted
#assert_proof_axioms receiver
end W2.Stream
