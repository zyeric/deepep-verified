import SiteReader
import FinalProject

/-! Regression tests. The release theorems do not import this file. -/

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Epoch
open CommVerify.EventGraph

variable {U B : Type} {P : Program U B Nat} {X : Execution U Nat}

inductive Phase where
  | old
  | reset
  | live
  deriving DecidableEq

-- API ordering must cover remote effects, not merely their issuers.
structure Cut (P : Program U B Nat) (X : Execution U Nat) where
  phase : U → Phase
  finish : U
  prepare : U
  launch : U
  retire : ∀ w, P.access w = .write → phase w = .old → X.cause w finish
  retireRead : ∀ r, P.access r = .read → phase r = .old → X.cause r finish
  api : X.cause finish prepare
  ordered : X.cause prepare launch
  setup : ∀ w, P.access w = .write → phase w = .reset →
    X.cause prepare w ∧ X.cause w launch
  active : ∀ e, P.access e ≠ .other → phase e = .live → X.cause launch e

namespace Cut
variable (c : Cut P X)

-- Select only the coherence-maximal write of the prefix at each cell.
-- No choice of a representative by payload equality.
def entry (w : U) : Prop :=
  P.access w = .write ∧ c.phase w ≠ .live ∧
    ∀ z, c.phase z ≠ .live → ¬X.coherence w z

noncomputable def program : Program U B Nat := by
  classical
  exact { P with
    initializes := c.entry
    access := fun e => if c.phase e = .live ∨ c.entry e then P.access e else .other }

noncomputable def exec : Execution U Nat :=
  { X with coherence := fun u v =>
      c.program.access u = .write ∧ c.program.access v = .write ∧ X.coherence u v }

theorem live {e : U} (h : c.phase e = .live) : c.program.access e = P.access e := by
  simp [program,h]

theorem read {e : U} (h : c.program.access e = .read) :
    P.access e = .read ∧ c.phase e = .live := by
  simp only [program] at h
  split at h
  · rename_i g
    exact ⟨h,g.resolve_right (fun init => by simp [entry,h] at init)⟩
  · contradiction

theorem write {w : U} (h : c.program.access w = .write) :
    P.access w = .write ∧ (c.phase w = .live ∨ c.entry w) := by
  simp only [program] at h
  split at h
  · exact ⟨h,by assumption⟩
  · contradiction

theorem retained {w : U} (h : c.entry w) : c.program.access w = .write := by
  simp [program,h,h.1]

theorem prior (ok : Consistent P X) {w : U} (wr : P.access w = .write)
    (past : c.phase w ≠ .live) : X.cause w c.launch := by
  cases e : c.phase w with
  | old => exact ok.causeTrans (c.retire _ wr e) (ok.causeTrans c.api c.ordered)
  | reset => exact (c.setup w wr e).2
  | live => contradiction

theorem survives (ok : Consistent P X) {r : U} (rd : c.program.access r = .read) :
    c.program.access (X.readsFrom r) = .write := by
  obtain ⟨readable,now⟩ := c.read rd
  have wr := ok.rfIsWrite readable
  by_cases h : c.phase (X.readsFrom r) = .live
  · rw [c.live h]; exact wr
  refine c.retained ⟨wr,h,?_⟩
  intro z past newer
  exact ok.noOlderSource readable
    (ok.causeTrans (c.prior ok (ok.coherenceTyped newer).2.1 past)
      (c.active r (by simp [readable]) now)) newer

theorem consistent (ok : Consistent P X) : Consistent c.program c.exec where
  rfIsWrite := c.survives ok
  rfSameAddress h := ok.rfSameAddress (c.read h).1
  valueAgreement h := ok.valueAgreement (c.read h).1
  programOrderCausal := ok.programOrderCausal
  directSyncCausal h := ok.directSyncCausal (c.read h).1
  causeTrans := ok.causeTrans
  causeIrrefl := ok.causeIrrefl
  coherenceTyped h := ⟨h.1,h.2.1,(ok.coherenceTyped h.2.2).2.2⟩
  coherenceTrans a b := ⟨a.1,b.2.1,ok.coherenceTrans a.2.2 b.2.2⟩
  coherenceIrrefl e h := ok.coherenceIrrefl e h.2.2
  coherenceTotal a b eq ne := by
    rcases ok.coherenceTotal (c.write a).1 (c.write b).1 eq ne with lt|gt
    · exact .inl ⟨a,b,lt⟩
    · exact .inr ⟨b,a,gt⟩
  causalWritesCoherent a b eq lt :=
    ⟨a,b,ok.causalWritesCoherent (c.write a).1 (c.write b).1 eq lt⟩
  initializationCoherent := by
    intro u v a b eq init later
    obtain ⟨wr,g⟩ := c.write b
    exact ⟨a,b,ok.causalWritesCoherent (c.write a).1 wr eq
      (ok.causeTrans (c.prior ok init.1 init.2.1)
        (c.active v (by simp [wr]) (g.resolve_right later)))⟩
  noCommunicationCycle := by
    intro u v lt co
    apply ok.noCommunicationCycle lt
    cases co with
    | readsFrom rd => exact .readsFrom (c.read rd).1
    | fromRead rd newer => exact .fromRead (c.read rd).1 newer.2.2

theorem unique (ok : Consistent P X) {u v : U} (a : c.entry u) (b : c.entry v)
    (eq : P.address u = P.address v) : u = v := by
  apply Classical.byContradiction
  intro ne
  rcases ok.coherenceTotal a.1 b.1 eq ne with h|h
  · exact a.2.2 _ b.2.1 h
  · exact b.2.2 _ a.2.1 h

-- A setup write with no competing setup write on this cell
-- replaces the whole prefix at the cell, independent of its value.
theorem resetEntry (ok : Consistent P X) {w : U} (wr : P.access w = .write)
    (reset : c.phase w = .reset)
    (sole : ∀ z, P.access z = .write → c.phase z = .reset → P.address z = P.address w → z = w) :
    c.entry w := by
  refine ⟨wr,by simp [reset],?_⟩
  intro z pre co
  obtain ⟨_,wz,eq⟩ := ok.coherenceTyped co
  cases phase : c.phase z with
  | live => contradiction
  | old =>
    have older := ok.causalWritesCoherent wz wr eq.symm
      (ok.causeTrans (c.retire z wz phase) (ok.causeTrans c.api (c.setup w wr reset).1))
    exact ok.coherenceIrrefl _ (ok.coherenceTrans co older)
  | reset => exact ok.coherenceIrrefl _ (by rw [sole z wz phase eq.symm] at co; exact co)

-- Conversely, all previous observed reads must retire before the next
-- setup or active writer can touch a reused cell.
theorem pastReader (ok : Consistent P X) {r w : U} (rd : P.access r = .read)
    (old : c.phase r = .old) (wr : P.access w = .write) (later : c.phase w ≠ .old) :
    X.cause r w := by
  apply ok.causeTrans (c.retireRead _ rd old)
  apply ok.causeTrans c.api
  cases phase : c.phase w with
  | old => contradiction
  | reset => exact (c.setup w wr phase).1
  | live => exact ok.causeTrans c.ordered (c.active w (by simp [wr]) phase)

#assert_proof_axioms pastReader
#assert_proof_axioms resetEntry
#assert_proof_axioms consistent
#assert_proof_axioms unique
end Cut

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Epoch


namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Epoch
open CommVerify.EventGraph

namespace Negative

-- A single counter and an acquire returning the previous positive tail.
-- false = joined, no clearing store. true = clearing store, no join.
inductive Evt where
  | last
  | finish
  | prepare
  | clear
  | launch
  | poll
  deriving DecidableEq

def time (late : Bool) : Evt → Nat
  | .last => if late then 4 else 0
  | .finish => if late then 5 else 1
  | .prepare => 2
  | .clear => 3
  | .launch => 6
  | .poll => 7

def kind (late : Bool) : Evt → Access
  | .last => .write
  | .clear => if late then .write else .other
  | .poll => .read
  | _ => .other

def phase : Evt → Phase
  | .last | .finish => .old
  | .clear | .prepare => .reset
  | _ => .live

def prog (late : Bool) : Program Evt A Nat where
  access := kind late
  address _ := tailCell
  writeValue w := if w = .last then 128 else 0
  programOrder _ _ := False
  release w := w = .last
  acquire w := w = .poll
  scopeCompatible _ _ := True
  initializes _ := False

def run (late : Bool) : Execution Evt Nat where
  readsFrom _ := .last
  readValue _ := 128
  cause u v := time late u < time late v
  coherence u v := kind late u = .write ∧ kind late v = .write ∧ time late u < time late v

local instance (late : Bool) (a b : Evt) : Decidable ((run late).cause a b) :=
  Nat.decLt (time late a) (time late b)

theorem wake (late : Bool) : Consistent (prog late) (run late) where
  rfIsWrite _ := rfl
  rfSameAddress _ := rfl
  valueAgreement _ := rfl
  programOrderCausal h := False.elim h
  directSyncCausal := by
    intro r _ _ acquire _
    change r = .poll at acquire
    subst r
    cases late <;> decide
  causeTrans := Nat.lt_trans
  causeIrrefl _ := Nat.lt_irrefl _
  coherenceTyped h := ⟨h.1,h.2.1,rfl⟩
  coherenceTrans a b := ⟨a.1,b.2.1,Nat.lt_trans a.2.2 b.2.2⟩
  coherenceIrrefl _ h := Nat.lt_irrefl _ h.2.2
  coherenceTotal := by
    intro u v wu wv _ ne
    have times : time late u ≠ time late v := by
      cases late <;> cases u <;> cases v <;> first | exact False.elim (ne rfl) | decide
    rcases Nat.lt_or_gt_of_ne times with lt|gt
    · exact .inl ⟨wu,wv,lt⟩
    · exact .inr ⟨wv,wu,gt⟩
  causalWritesCoherent a b _ lt := ⟨a,b,lt⟩
  initializationCoherent _ _ _ h := False.elim h
  noCommunicationCycle := by
    intro u v h comm
    cases comm with
    | readsFrom rd =>
      cases late <;> cases u <;> first | contradiction | (simp [run,time] at h)
    | fromRead _ co =>
      have later := co.2.2
      have wr := co.2.1
      cases late <;> cases u <;> first | contradiction | (simp [run,time] at later)

def noClear : Cut (prog false) (run false) where
  phase := phase
  finish := .finish
  prepare := .prepare
  launch := .launch
  retire := by intro w _ h; cases w <;> first | contradiction | decide
  retireRead := by intro r rd h; cases r <;> contradiction
  api := by decide
  ordered := by decide
  setup := by intro w wr h; cases w <;> contradiction
  active := by intro w a h; cases w <;> first | contradiction | exact False.elim (a rfl) | decide

theorem missingClear :
    Consistent noClear.program noClear.exec ∧
    noClear.entry .last ∧ noClear.program.access .poll = .read ∧
    noClear.exec.readValue .poll = 128 ∧
    ¬∃ w, noClear.phase w = .reset ∧ (prog false).access w = .write := by
  refine ⟨noClear.consistent (wake false),⟨rfl,by decide,?_⟩,
    (noClear.live (e:=.poll) rfl).trans rfl,rfl,?_⟩
  · intro z _ co
    have wr := co.2.1
    have t := co.2.2
    cases z <;> first | contradiction | (simp [run,time] at t)
  · rintro ⟨w,h,wr⟩
    cases w <;> contradiction

theorem missingJoin :
    Consistent (prog true) (run true) ∧
    (run true).cause .prepare .clear ∧ (run true).cause .clear .launch ∧
    (run true).cause .last .finish ∧ (run true).cause .launch .poll ∧
    ¬ (run true).cause .finish .prepare ∧
    (prog true).writeValue .clear = 0 ∧ (run true).coherence .clear .last ∧
    (run true).readsFrom .poll = .last ∧ (run true).readValue .poll = 128 := by
  exact ⟨wake true,by decide,by decide,by decide,by decide,by decide,rfl,⟨rfl,rfl,by decide⟩,rfl,rfl⟩

#assert_proof_axioms missingClear
#assert_proof_axioms missingJoin
end Negative

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Epoch

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Examples
-- Sensitivity check on lane one's private cursor. Only that lane
-- at ticket 4 substitutes a previous generation's domain.
def altered (b : Frame) (i : Nat) := (b.src (if i=4 then 0 else i)).val
def check (b : Frame) :=
  dst b 4 = 192 ∧ dst b 5 = 193 ∧ (b.src 0).val = 0 ∧
  (b.src 4).val = 1 ∧ (b.src 5).val = 1 ∧
  192 + prefixCount (altered b) 1 4 = dst b 4 ∧
  192 + prefixCount (altered b) 1 5 = dst b 4

-- The check reads six source domains and two row indices. Keep exactly
-- those fields of a frame. Other fields are inert, so this is a witness
-- for check, not a claim that the full execution contracts hold.
def sixTickets : Frame :=
  let empty : N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Hit := default
  let s : N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Shape :=
    ⟨7, 1, [], [default, default, default, default,
      { empty with target := 192 }, { empty with target := 193 }]⟩
  ⟨⟨s, ⟨[], [], []⟩,
    ⟨[], [], [], [], [], [], [[], [], [], [], [], [], [],
      [⟨0,0,0,0,1,0,128⟩, ⟨0,1,1,1,0,0,128⟩, ⟨0,2,2,0,1,0,128⟩,
       ⟨0,3,3,1,0,0,128⟩, ⟨1,0,4,0,1,1,128⟩, ⟨1,1,5,1,0,1,128⟩]],
      [], [], []⟩, [], fun _ _ _ => (0,0), [], []⟩,
    ⟨[], [], []⟩, s, []⟩

theorem staleCursor :
    check sixTickets ∧
    192 + prefixCount (fun i => (sixTickets.src i).val) 1 5 = 193 ∧
    192 + prefixCount (altered sixTickets) 1 5 = 192 := by
  unfold check
  decide +kernel

#assert_proof_axioms staleCursor

theorem reject {b : Frame} {x y z v X} (h : Profile b) (shape : check b)
    (e : Contracts b x y z v X) : laneSource X 1 4 ≠ altered b 4 := by
  have actual : laneSource X 1 4 = (b.src 4).val := (e.run h.toLayout).lane h.toLayout 4 1
  rw [actual,shape.2.2.2.1,altered,ite_eq_left rfl,shape.2.2.1]
  decide

theorem rejectPrior {b : Frame} {x y z v X} (h : Profile b) (e : Contracts b x y z v X)
    (j : J) (p : Port) (cell) :
    X.readsFrom (fetch j p) ≠ add (.prior cell) := by
  rw [(e.run h.toLayout).source h.toLayout]
  intro bad;cases bad

theorem rejectEarly {b : Frame} {x y z v X} (e : Contracts b x y z v X) (j : J) (w : W) :
    ¬X.cause (pay b j) (item j (.out (.x w))) := by
  intro early
  exact e.ok.causeIrrefl _ (e.ok.causeTrans early
    (e.ok.causeTrans (e.edges.complete j w) (e.ok.causeTrans (e.edges.waited j) (e.edges.refund j))))

#assert_proof_axioms reject
#assert_proof_axioms rejectPrior
#assert_proof_axioms rejectEarly
end Examples
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
