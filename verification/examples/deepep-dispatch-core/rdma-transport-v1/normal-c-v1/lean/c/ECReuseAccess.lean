import O1Ballots

/-!
Use the F2 demand predicate in both directions. Start with an arbitrary
N9 event of this ticket in the original execution, including untrusted
slot and mask arguments. F2 and the native sequence recover its unique
clock and check its kind. The two maxima below distinguish the last
read request from the last required control endpoint.
-/
namespace EveningC.Reuse
open Q1.Progress Q1.Progress.Output
open Q1.Progress.Native.Joint (Occurrence Ballot Prior Chosen)
open ForwardCredit (Use Need)
open N9.ForwarderBatch (Event)

variable {a : Input} {u : Run a} {c d : D} {r r' : R} {s : S}
  {q i j p l b e z k m i' : Nat} {op op' : Use}

inductive Access (u : Run a) (d : D) (s : S) (r : R) (q : Nat) : Use → Nat → Prop where
  | inspect {i slot mask : Nat} : u.event d r i = some (.inspect s q slot mask) →
      Access u d s r q .metadata i
  | copy {i slot : Nat} : u.event d r i = some (.copyToNvl s q slot) →
      Access u d s r q .copy i
  | wait {i : Nat} : u.event d r i = some (.fullWait s q) → Access u d s r q .wait i

def stage : Use → Native.Joint.Stage
  | .metadata => .inspect
  | .copy => .copy
  | .wait => .close

private def tag : Event → Option Use
  | .inspect .. => some .metadata
  | .copyToNvl .. => some .copy
  | .fullWait .. => some .wait
  | _ => none

theorem Access.canonical (h : Native.Occurs u d r s i q op) : Access u d s r q op i := by
  cases op with
  | metadata => exact .inspect h.2.2
  | copy =>
    obtain ⟨_,ev⟩ := h.2.2
    exact .copy ev
  | wait => exact .wait h.2.2

theorem Access.position (h : Access u d s r q op i) : Occurrence u d r s q (stage op) i := by
  cases h with
  | inspect ev => exact ⟨_,ev,.inspect _ _⟩
  | copy ev => exact ⟨_,ev,.copy _⟩
  | wait ev => exact ⟨_,ev,.wait⟩

theorem Access.unique (h : Access u d s r q op i) (g : Access u d s r q op i') : i = i' :=
  h.position.unique g.position

private theorem logged (h : Access u d s r q op i) :
    ∃ ev, u.event d r i = some ev ∧ tag ev = some op := by
  cases h with
  | inspect ev | copy ev | wait ev => exact ⟨_,ev,rfl⟩

theorem Access.sameTick (h : Access u d s r q op i) (g : Access u d s r' q op' i) :
    r = r' ∧ op = op' := by
  obtain ⟨x,hx,tx⟩ := logged h
  obtain ⟨y,hy,ty⟩ := logged g
  obtain ⟨_,reader,eq⟩ :=
    Native.only (o := u.offer i) (d := d) (d' := d) (r := r) (r' := r')
      (e := x) (f := y) (u.reached i) hx hy
  exact ⟨reader,Option.some.inj (tx.symm.trans ((congrArg tag eq).trans ty))⟩

theorem Access.demand (h : Access u d s r q op i)
    (row : Native.Sequence u d s r q j p l b e z) (c : D) :
    Need (CreditBridge.spec a c d s) r q op := by
  cases h with
  | inspect => exact True.intro
  | copy ev => exact (copyStep ev).1
  | wait ev =>
    rcases row.route with ⟨_,_,skip⟩|⟨on,_⟩
    · have atEnd : Occurrence u d r s q .close e := ⟨_,skip.2.2,.skip⟩
      have eq : i = e := Occurrence.unique ⟨_,ev,.wait⟩ atEnd
      subst e
      have other := skip.2.2
      rw [ev] at other
      cases Option.some.inj other
    · exact on

/-- A skipped ticket still has its inspection. A spurious copy or wait
cannot be hidden outside the prefix by choosing another event time. -/
theorem needed (row : Native.Sequence u d s r q j p l b e z) (c : D) (op : Use) :
    Need (CreditBridge.spec a c d s) r q op ↔
      ∃ i, l < i ∧ i < z ∧ Native.Occurs u d r s i q op ∧
        ∀ j, Access u d s r q op j → j = i := by
  constructor
  · intro demand
    obtain ⟨f,lo,hi,h⟩ :=
      Native.Sequence.needed (CreditBridge.spec a c d s).key row op demand
    exact ⟨f,lo,hi,h,fun _ other => other.unique (Access.canonical h)⟩
  · rintro ⟨_,_,_,h,_⟩
    exact (Access.canonical h).demand row c

theorem Access.beforeReport (h : Access u d s r q op i)
    (row : Native.Sequence u d s r q j p l b e z) :
    l < i ∧ b ≤ i ∧ i ≤ e ∧ i < z ∧ Native.Occurs u d r s i q op ∧
      (op ≠ .wait → i < e) := by
  obtain ⟨f,lo,hi,actual,only⟩ := (needed row 0 op).mp (h.demand row 0)
  have eq := only i h
  subst f
  obtain ⟨_,_,be,_,_⟩ := row.clocks
  cases op with
  | metadata =>
    have same := h.unique (.inspect row.inspect.2.2)
    exact ⟨lo,Nat.le_of_eq same.symm,by omega,hi,actual,fun _ => by omega⟩
  | copy =>
    have on : (a.cfg d r).routed s q = true := h.demand row 0
    rcases row.route with ⟨off,_⟩|⟨_,atCopy,lt,gt,copy,_⟩
    · exact (Bool.false_ne_true (off.symm.trans on)).elim
    obtain ⟨_,ev⟩ := copy.2.2
    have same := h.unique (.copy ev)
    exact ⟨lo,by omega,by omega,hi,actual,fun _ => by omega⟩
  | wait =>
    have same : i = e := h.position.unique (Native.Joint.atClose row.route)
    exact ⟨lo,by omega,Nat.le_of_eq same,hi,actual,fun ne => (ne rfl).elim⟩

/-- 'true' also counts matching waits. A skip itself is not a load. -/
def included (withWait : Bool) (op : Use) := withWait = true ∨ op ≠ .wait

structure Latest (u : Run a) (d : D) (s : S) (q : Nat) (withWait : Bool)
    (r : R) (op : Use) (i : Nat) : Prop where
  actual : Access u d s r q op i
  allowed : included withWait op
  maximum : ∀ r' op' i', included withWait op' → Access u d s r' q op' i' → i' ≤ i

variable {withWait : Bool}

theorem Latest.unique (h : Latest u d s q withWait r op i)
    (g : Latest u d s q withWait r' op' i') : i = i' ∧ r = r' ∧ op = op' := by
  have eq := Nat.le_antisymm (g.maximum _ _ _ h.allowed h.actual)
    (h.maximum _ _ _ g.allowed g.actual)
  subst i'
  exact ⟨rfl,h.actual.sameTick g.actual⟩

theorem Latest.kind (h : Latest u d s q withWait r op i)
    (row : Native.Sequence u d s r q j p l b e z) :
    op = if (a.cfg d r).routed s q then (if withWait then .wait else .copy) else .metadata := by
  rcases row.route with ⟨off,_⟩|⟨on,f,lo,hi,copy,wait⟩
  · rw [ite_eq_right (by simp [off])]
    cases op with
    | metadata => rfl
    | copy | wait =>
      have hit : (a.cfg d r).routed s q = true := h.actual.demand row 0
      exact (Bool.false_ne_true (off.symm.trans hit)).elim
  rw [ite_eq_left on]
  obtain ⟨_,ev⟩ := copy.2.2
  have copied : Access u d s r q .copy f := .copy ev
  cases op with
  | metadata =>
    have same := h.actual.unique (.inspect row.inspect.2.2)
    have le := h.maximum r .copy f (.inr (by decide)) copied
    omega
  | copy =>
    cases withWait with
    | false => rfl
    | true =>
      have same := h.actual.unique copied
      have le := h.maximum r .wait e (.inl rfl) (.wait wait.2.2)
      omega
  | wait =>
    rcases h.allowed with eq | ne
    · rw [eq]; rfl
    · exact (ne rfl).elim

private theorem maximum {P : Nat → Prop} {n : Nat} (nonempty : ∃ i, P i)
    (upper : ∀ i, P i → i ≤ n) : ∃ i, P i ∧ ∀ j, P j → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i,h⟩ := nonempty
    exact ⟨i,h,fun j p => Nat.le_trans (upper j p) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases top : P (n+1)
    · exact ⟨_,top,upper⟩
    apply ih
    intro i p
    have ne : i ≠ n+1 := fun eq => top (eq ▸ p)
    have := upper i p
    omega

variable {B : Launch} {v : Pair.Trace B} {t start lock mark : Nat}

theorem Access.chosen (h : Access (v.channel c) d s r q op i) : Chosen v c i := by
  obtain ⟨_,ev,_⟩ := logged h
  exact Native.Joint.eventChosen ev

theorem latestAccess (old : Prior B c (v.channel c) d s q j m t start lock mark p l)
    (withWait : Bool) :
    ∃ r op i, Latest (v.channel c) d s q withWait r op i ∧
      Chosen v c i ∧ l < i ∧ i < j := by
  let atTime := fun i => ∃ r op, included withWait op ∧ Access (v.channel c) d s r q op i
  have someTime : ∃ i, atTime i := by
    obtain ⟨b,_,_,_,ballot⟩ := old.rows 0
    exact ⟨b,0,.metadata,.inr (by decide),.inspect ballot.path.inspect.2.2⟩
  have bound : ∀ i, atTime i → i ≤ j := by
    rintro i ⟨r,op,_,act⟩
    obtain ⟨_,_,_,_,ballot⟩ := old.rows r
    have hi := (act.beforeReport ballot.path).2.2.2.1
    exact Nat.le_of_lt (Nat.lt_trans hi ballot.path.clocks.2.2.2.2)
  obtain ⟨i,⟨r,op,allow,act⟩,all⟩ := maximum someTime bound
  obtain ⟨_,_,_,_,ballot⟩ := old.rows r
  obtain ⟨lo,_,_,hi,_⟩ := act.beforeReport ballot.path
  exact ⟨r,op,i,⟨act,allow,fun r' op' i' ok g => all i' ⟨r',op',ok,g⟩⟩,
    act.chosen,lo,Nat.lt_trans hi ballot.path.clocks.2.2.2.2⟩

#assert_proof_axioms Access.sameTick
#assert_proof_axioms needed
#assert_proof_axioms Access.beforeReport
#assert_proof_axioms Latest.unique
#assert_proof_axioms Latest.kind
#assert_proof_axioms latestAccess
#print axioms needed
#print axioms latestAccess
end EveningC.Reuse
