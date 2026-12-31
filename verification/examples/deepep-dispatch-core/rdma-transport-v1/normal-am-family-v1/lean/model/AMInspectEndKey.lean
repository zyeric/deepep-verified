import AMInspectEndAll

/-! Reverse entry. In a cold completed run, the domain of checks
is precisely the in-range tickets crossed with all eight readers.
Every key specifies one check, including a reader with bit zero. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open EveningC.Reuse (Access)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {d c : D} {s : S} {r : R} {j i : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v}
open CommVerify.EventGraph (Execution)
open EveningC (Read)
open Native.Joint (Token Readout)
variable {rel : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
local notation "G" => added z p rel F
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
open EveningC.Reuse.Projection (Op)

def CheckKey (x : Checks p) (d c : D) (s : S) (r : R) (j : Nat) :=
  ∃ i, Access (v.channel c) d s r j .metadata i ∧ x.val = checkMask p d c s r j i

variable {x y : Checks p} {d' c' : D} {s' : S} {r' : R} {j' : Nat}

theorem CheckKey.only (l : CheckKey x d c s r j) (m : CheckKey y d c s r j) : x = y := by
  obtain ⟨i,a,first⟩ := l
  obtain ⟨k,b,last⟩ := m
  have eq := a.unique b
  subst k
  exact Subtype.ext (first.trans last.symm)

theorem CheckKey.names (l : CheckKey x d c s r j) (m : CheckKey x d' c' s' r' j') :
    d = d' ∧ c = c' ∧ s = s' ∧ r = r' ∧ j = j' := by
  obtain ⟨i,_,first⟩ := l
  obtain ⟨k,_,last⟩ := m
  have name : (d,Op.get c s r j .metadata i .mask) =
      (d',Op.get c' s' r' j' .metadata k .mask) := Sum.inl.inj (first.symm.trans last)
  obtain ⟨dest,rest⟩ := Prod.mk.inj name
  obtain ⟨ch,src,reader,num,_,_,_⟩ := Op.get.inj rest
  exact ⟨dest,ch,src,reader,num⟩

theorem checkKey_iff (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
    (p : Posting v) (r : R) :
    j < (B.slice c).total d s ↔ ∃ x : Checks p,
      CheckKey x d c s r j ∧ ∀ y : Checks p, CheckKey y d c s r j → y = x := by
  constructor
  · intro high
    obtain ⟨_,_,i,_,_,row⟩ :=
      Native.Joint.readout (u := v.channel c) (d := d) (s := s) (r := r) (q := j) (N := n)
        (Native.coldChannel v cold c) (Nat.lt_of_lt_of_eq high ((done.complete c).reports d r s).symm)
    have act : Access (v.channel c) d s r j .metadata i := .inspect row.path.inspect.2.2
    let x : Checks p := ⟨checkMask p d c s r j i,d,c,s,r,j,i,act,rfl⟩
    have key : CheckKey x d c s r j := ⟨i,act,rfl⟩
    exact ⟨x,key,fun _ other => other.only key⟩
  rintro ⟨_,⟨i,act,_⟩,_⟩
  obtain ⟨_,_,_,_,_,_,row⟩ := inspectionRow cold done act
  exact row.path.inspect.live.2.2.2

theorem CheckRecord.key {t send land close report : Nat}
    (rec0 : CheckRecord z p rel X F Y x d c s r j t send land i close report) :
    CheckKey x d c s r j := ⟨i,.inspect rec0.logged,rec0.named⟩

theorem byReader (good : Whole z p rel X F Y) (fixed0 : OnGraph z)
    (binds : Bound z p F) (run : Running z p rel X)
    (high : j < (B.slice c).total d s) (r : R) :
    ∃ x : Checks p, (∀ y : Checks p, CheckKey y d c s r j → y = x) ∧
      ∃ t send land i close report,
        CheckRecord z p rel X F Y x d c s r j t send land i close report := by
  obtain ⟨x,key,only⟩ := (checkKey_iff h.cold done p r).mp high
  obtain ⟨d',c',s',r',j',t,send,land,i,close,report,rec0⟩ := everyCheck good fixed0 binds run x
  obtain ⟨dest,ch,src,reader,num⟩ := key.names rec0.key
  subst d'
  subst c'
  subst s'
  subst r'
  subst j'
  exact ⟨x,only,t,send,land,i,close,report,rec0⟩

#assert_proof_axioms CheckKey.only
#assert_proof_axioms CheckKey.names
#assert_proof_axioms checkKey_iff
#assert_proof_axioms CheckRecord.key
#assert_proof_axioms byReader
#print axioms checkKey_iff
#print axioms byReader
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
