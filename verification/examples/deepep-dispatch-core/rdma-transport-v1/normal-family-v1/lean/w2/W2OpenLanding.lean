import W2OpenLimit
import ECReserved

/-!
One actual trace, even a permanently stalled one. The landing projection
uses exactly the strengthened timestamp convention from ECReserved:
write on reservation, read on inspect or copy. This is not a device
visibility rule. A missing reader never removes its writer.
-/
namespace W2.Open.Landing
open Q1.Progress Q1.Progress.Output
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut EveningC.Reuse EveningC.Reuse.Projection
open scoped Classical

variable {B : Launch} {v : Pair.Trace B} {d c : D} {s : S}
  {n m q t p i : Nat} {a : Direct.Bytes B d} {f : F} {r : R} {op : ForwardCredit.Use}

noncomputable def slice (v : Pair.Trace B) (a : Direct.Bytes B d) (n : Nat) :=
  replace (schedule v n a) (active v d n)

def Ever (v : Pair.Trace B) (d c : D) (s : S) (q : Nat) :=
  ∃ n, HasPack v d n c s q

noncomputable def mark (v : Pair.Trace B) (d : D) : Op → Time
  | .put c s q f =>
    if h : Ever v d c s q then stamp v d h.choose (.put c s q f) else (0,1)
  | .get _ _ _ _ _ i _ => (i,0)
  | .port i => (i,0)

noncomputable def word (v : Pair.Trace B) (a : Direct.Bytes B d) : Op → Nat
  | .put c s q f =>
    if h : Ever v d c s q then value v h.choose a (.put c s q f) else 0
  | _ => 0

noncomputable def access (v : Pair.Trace B) (d : D) : Op → CommVerify.EventGraph.Access
  | .put c s q _ => if Ever v d c s q then .write else .other
  | .get c s r q op i f =>
    if Access (v.channel c) d s r q op i ∧ ReadsWord op f then .read else .other
  | .port _ => .other

noncomputable def graph (v : Pair.Trace B) (a : Direct.Bytes B d) : Schedule Op Direct.Cell :=
  ⟨access v d,address,word v a,mark v d,source⟩

theorem unique {m u j : Nat} (pack : Reserved v d n c s q t p)
    (also : Reserved v d m c s q u j) : t = u ∧ p = j := by
  have id := ticketUnique pack.member also.member (pack.ticket.trans also.ticket.symm)
  subst u
  exact ⟨rfl,Native.Joint.packUnique pack.pack also.pack⟩

theorem present (pack : Reserved v d n c s q t p) (m : Nat) :
    HasPack v d m c s q ↔ p < m := by
  constructor
  · rintro ⟨_,_,other⟩
    rw [(unique pack other).2]
    exact other.before
  exact fun lt => ⟨t,p,lt,pack.pack,pack.member,pack.ticket⟩

theorem marked (pack : Reserved v d n c s q t p) (f : F) :
    mark v d (.put c s q f) = (p,1) := by
  have found : Ever v d c s q := ⟨n,t,p,pack⟩
  rw [mark,dite_eq_left found]
  obtain ⟨_,_,selected⟩ := found.choose_spec
  rw [putTime selected,(unique selected pack).2]

theorem payload (a : Direct.Bytes B d) (pack : Reserved v d n c s q t p) (f : F) :
    word v a (.put c s q f) = packet a c s t f := by
  have found : Ever v d c s q := ⟨n,t,p,pack⟩
  rw [word,dite_eq_left found]
  obtain ⟨_,_,selected⟩ := found.choose_spec
  rw [packetValue a selected,(unique selected pack).1]

theorem accessAt (v : Pair.Trace B) (a : Direct.Bytes B d) (n : Nat) (e : Op) :
    (slice v a n).access e = (window (graph v a) n).access e := by
  change active v d n e =
    if (mark v d e).1 < n then access v d e else .other
  cases e with
  | put c s q f =>
    by_cases somePack : Ever v d c s q
    · obtain ⟨_,_,pack⟩ := somePack.choose_spec
      rw [active,marked pack,access,ite_eq_left somePack]
      simp only [present pack]
    · have no : ¬ HasPack v d n c s q := fun h => somePack ⟨n,h⟩
      simp [active,access,somePack,no]
  | get c s r q op i f =>
    by_cases early : i < n
    · simp [active,mode,mark,access,AtRead,early]
    · simp [active,mode,mark,AtRead,early]
  | port => simp [active,access]

theorem projects (cold : v.state 0 = Pair.initial B) (a : Direct.Bytes B d) :
    Projects (graph v a) (slice v a) := by
  refine ⟨accessAt v a,fun _ => rfl,fun _ => rfl,?_,?_,
    fun n => tailIntervals (enlarged cold n a)⟩
  · intro n e live
    change active v d n e ≠ .other at live
    change stamp v d n e = mark v d e
    cases e with
    | get | port => rfl
    | put c s q f =>
      by_cases has : HasPack v d n c s q
      · obtain ⟨_,_,pack⟩ := has
        rw [putTime pack,marked pack]
      · exact (live (by rw [active,ite_eq_right has])).elim
  intro n e wr
  change active v d n e = .write at wr
  change value v n a e = word v a e
  cases e with
  | get | port => rfl
  | put c s q f =>
    obtain ⟨_,_,pack⟩ := put_iff.mp wr
    rw [packetValue a pack,payload a pack]

/-- A single full execution and its time restrictions. No final state,
chosen continuation, service, Full or history assumption. -/
theorem coherent (cold : v.state 0 = Pair.initial B) (a : Direct.Bytes B d) :
    let g := graph v a
    Projects g (slice v a) ∧ Consistent (program g) (execution g) ∧
      ∀ n, Consistent (program (window g n)) (execution (window g n)) ∧
        Consistent (program (slice v a n)) (execution (slice v a n)) := by
  have link := projects cold a
  have globalOk := link.limit.consistent
  exact ⟨link,globalOk,fun n => ⟨windowConsistent globalOk n,(link.finite n).consistent⟩⟩

theorem readingAt :
    (slice v a n).access (.get c s r q op i f) = .read ↔ AtRead v d n c s r q op i f := by
  simp [slice,replace,active,mode]

theorem writingAt :
    (slice v a n).access (.put c s q f) = .write ↔ HasPack v d n c s q :=
  put_iff (f := f)

/-- At the instant of reservation no reader of this packet exists yet,
even a metadata-only inspection. A later access can never be backdated. -/
theorem uncovered (cold : v.state 0 = Pair.initial B) (a : Direct.Bytes B d)
    (pack : Reserved v d n c s q t p) (f : F) :
    (slice v a (p+1)).access (.put c s q f) = .write ∧
    (slice v a p).access (.put c s q f) ≠ .write ∧
    ¬ Used v d (p+1) c s q f ∧ ¬ Represented v d (p+1) c s q := by
  have no : ¬ Used v d (p+1) c s q f := by
    rintro ⟨_,_,_,act,early,field⟩
    obtain ⟨_,_,other,lt⟩ := act.reservation cold field.request early
    rw [← (unique pack other).2] at lt
    omega
  exact ⟨writingAt.mpr ((present pack _).mpr (Nat.lt_succ_self _)),
    fun wr => (Nat.lt_irrefl p) ((present pack _).mp (writingAt.mp wr)),no,
    fun h => no (representedUsed cold h f)⟩

/-- A later cut may introduce arbitrarily many new writers. Every
one of them is strictly later than every old read in this serial model,
independently of whether any of them already has a reader. -/
theorem added (cold : v.state 0 = Pair.initial B) (a : Direct.Bytes B d)
    {x z : Op} (h : (slice v a n).access x = .read)
    (old : (slice v a n).access z ≠ .write) (new : (slice v a m).access z = .write) :
    prior (graph v a) x z ∧
      ∀ X, Consistent (program (slice v a m)) X → X.cause x z ∧ X.readsFrom x ≠ z := by
  have link := projects cold a
  rw [link.active] at h old new
  have t := (reading.mp h).2
  have wr := writing.mp new
  have late : n ≤ ((graph v a).time z).1 :=
    Nat.le_of_not_gt fun lt => old (writing.mpr ⟨wr.1,lt⟩)
  have edge : prior (graph v a) x z := .inl (Nat.lt_of_lt_of_le t late)
  have observed : (slice v a m).access x = .read := by
    rw [link.active]
    exact reading.mpr ⟨(reading.mp h).1,Nat.lt_trans (Nat.lt_of_lt_of_le t late) wr.2⟩
  have wrote : (slice v a m).access z = .write := (link.active m z).trans new
  have point := (link.prior_iff (n := m) (i := x) (j := z)
    (by rw [observed]; decide) (by rw [wrote]; decide)).mpr edge
  exact ⟨edge,fun _ ok => ⟨ok.programOrderCausal point,
    ok.noFutureSource observed (ok.programOrderCausal point)⟩⟩

#assert_proof_axioms projects
#assert_proof_axioms coherent
#assert_proof_axioms uncovered
#assert_proof_axioms added
#print axioms coherent
end W2.Open.Landing
