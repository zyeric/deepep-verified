import EVVisitWait
import EVBilled

/-! A permutation indexed by the ORIGINAL source and token, with
range determined by input masks. The witness for an entry includes
the whole dynamic visit, both copies and all fields under the same
fixed graph. Works unchanged for an empty key set. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 36500000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

def Key (B : Launch) (d : D) (r : R) := {a : S × Nat // wants B d r a.1 a.2}
abbrev RowNumber (B : Launch) (d : D) (r : R) := Fin (hits B d r 0 + hits B d r 1)

theorem sizeAt (B : Launch) (d : D) (r : R) :
    (Output.keys B d r).length = hits B d r 0 + hits B d r 1 :=
  (Output.sizeEq B d r).trans (hits_eq B d r)

def RowEntry (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (d : D) (r : R) (a : S × Nat) (i : Nat) :=
  ∃ x : Visit v d m, x.row.r = r ∧ originKey x = a ∧ number x = i ∧
    VisitWait z p H Y x ∧
    (∀ w : Visit v d m, w.row.r = r → (originKey w = a ∨ number w = i) → w = x) ∧
    ∀ f, Lookup.answer z.observers d r a.1 a.2 f = some (outputWord u d r a.1 a.2 f) ∧
      ∀ k b, Night.Cell (Join.witness z p) k d r a.1 a.2 i f b ↔
        x.clock.finish < k ∧ b = outputWord u d r a.1 a.2 f

theorem rowEntry (g : Realized z p H Y) (x : Visit v d m) :
    RowEntry z p H Y d x.row.r (originKey x) (number x) := by
  have data := visitWait g.strength.fixed g.recorded x
  exact ⟨x,rfl,rfl,rfl,data,data.row.unique,fun f =>
    ⟨(data.row.fields f).answer,(data.row.fields f).logical⟩⟩

theorem entry_iff (g : Realized z p H Y) (a : S × Nat) :
    RowEntry z p H Y d r a i ↔ (Output.keys B d r)[i]? = some a := by
  constructor
  · rintro ⟨x,rfl,rfl,rfl,ok,_⟩
    exact ok.row.index
  intro hit
  obtain ⟨s,t⟩ := a
  obtain ⟨x,rank,key,pos,_⟩ := (g.rows.indexed d r s t i).mp hit
  rw [← rank,← key,← pos]
  exact rowEntry g x

def Directory (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (d : D) (r : R) :=
  ∃ rank : Key B d r → RowNumber B d r, ∃ source : RowNumber B d r → Key B d r,
    (∀ a, source (rank a) = a) ∧ (∀ j, rank (source j) = j) ∧
    ∀ a j, (rank a = j ↔ RowEntry z p H Y d r a.val j.val) ∧
      (source j = a ↔ (Output.keys B d r)[j.val]? = some a.val)

theorem directory (g : Realized z p H Y) (d : D) (r : R) : Directory z p H Y d r := by
  have fromKey (a : Key B d r) : ∃ j : RowNumber B d r, RowEntry z p H Y d r a.val j.val := by
    obtain ⟨x,rank,key,_⟩ := (g.rows.requested d r _ _).mp a.property
    have le : number x < (Output.keys B d r).length :=
      (g.rows.dense d r _).mpr ⟨x,rank,rfl,g.rows.every d x⟩
    refine ⟨⟨number x,Nat.lt_of_lt_of_eq le (sizeAt B d r)⟩,?_⟩
    change RowEntry z p H Y d r (a.val.1,a.val.2) (number x)
    have entry0 := rowEntry g x
    rw [rank,key] at entry0
    exact entry0
  have fromRow (j : RowNumber B d r) : ∃ a : Key B d r, RowEntry z p H Y d r a.val j.val := by
    obtain ⟨x,rank,pos,data⟩ := (g.rows.dense d r j.val).mp
      (Nat.lt_of_lt_of_eq j.isLt (sizeAt B d r).symm)
    have want := data.selected
    rw [rank] at want
    refine ⟨⟨originKey x,want⟩,?_⟩
    have entry0 := rowEntry g x
    rw [rank,pos] at entry0
    exact entry0
  let rank := fun a => (fromKey a).choose
  let source := fun j => (fromRow j).choose
  have atKey (a : Key B d r) (j : RowNumber B d r) :
      rank a = j ↔ RowEntry z p H Y d r a.val j.val := by
    constructor
    · rintro rfl
      exact (fromKey a).choose_spec
    rintro ⟨x,rx,ax,px,_,uniq,_⟩
    obtain ⟨y,ry,ay,py,_⟩ := (fromKey a).choose_spec
    have eq := uniq y ry (.inl ay)
    subst y
    exact Fin.ext (py.symm.trans px)
  have atRow (j : RowNumber B d r) (a : Key B d r) :
      source j = a ↔ (Output.keys B d r)[j.val]? = some a.val := by
    have actual := (entry_iff g _).mp (fromRow j).choose_spec
    constructor
    · rintro rfl
      exact actual
    exact fun hit => Subtype.ext (Option.some.inj (actual.symm.trans hit))
  exact ⟨rank,source,fun a => (atRow _ _).mpr ((entry_iff g _).mp (fromKey a).choose_spec),
    fun j => (atKey _ _).mpr (fromRow j).choose_spec,fun a j => ⟨atKey a j,atRow j a⟩⟩

#assert_proof_axioms sizeAt
#assert_proof_axioms rowEntry
#assert_proof_axioms entry_iff
#assert_proof_axioms directory
#print axioms directory
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
