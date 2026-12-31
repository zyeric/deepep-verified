import NWHistory

/-! The output is read from each execution, with no correctness, RF,
placement, completion, provider or future assumption in the observation. -/
namespace Q1.Progress.Output.Dispatch.Late.Night
open CommVerify.EventGraph (Consistent Execution)
open CommVerify.DeepEP.Normal (Q F)
open _root_.W2.Stream
set_option maxRecDepth 65536
set_option maxHeartbeats 11000000
variable {B : Launch} {v : Pair.Trace B} {u : DLayout.SharedInput B}
  {cold : v.state 0 = Pair.initial B} {p : Posting v} {k n : Nat}
  {X Y : Execution (Event p) Nat} {d : D} {r : R} {s : S} {t j value : Nat} {f : F}

def Cell (X : Execution (Event p) Nat) (k : Nat) (d : D) (r : R)
    (s : S) (t j : Nat) (f : F) (value : Nat) : Prop :=
  ∃ e : Ended v, e.last < k ∧ e.issue.d = d ∧ e.issue.r = r ∧
    e.issue.item.key B = (s,t) ∧ e.dest = (d,r,j) ∧
    X.readValue (fetch p e f) = value

def Has (v : Pair.Trace B) (k : Nat) (d : D) (r : R) (s : S) (t j : Nat) :=
  ∃ item, Actual v d r k item ∧ item.key B = (s,t) ∧ item.row B d r = j

theorem meaning (ok : Consistent (prefixAt u.bytes cold p k) X) :
    Cell X k d r s t j f value ↔ Has v k d r s t j ∧
      Q.spec ((u.bytes d).input r) s t f = value := by
  constructor
  · rintro ⟨e,lt,rfl,rfl,key,dest,rfl⟩
    have a := (e.byTime k).mp lt
    refine ⟨⟨e.issue.item,a,key,congrArg (fun w => w.2.2) dest⟩,?_⟩
    have read := (_root_.W2.Stream.observed ok e lt (.x 0) 0 f).2.2.loaded
    let x : Direct.Row v e.issue.d k := ⟨e.issue.r,e.issue.item,a⟩
    have eq : e.result u.bytes f = Q.spec ((u.bytes e.issue.d).input e.issue.r)
        (e.issue.item.key B).1 (e.issue.item.key B).2 f :=
      congrFun ((u.bytes e.issue.d).compute x) f
    rw [key] at eq
    exact (read.trans eq).symm
  rintro ⟨⟨item,a,key,rfl⟩,rfl⟩
  obtain ⟨w,l⟩ := line cold a
  let x : Direct.Row v d k := ⟨r,item,a⟩
  let e := endedRow x l
  refine ⟨e,l.ended,rfl,rfl,key,rfl,?_⟩
  have read := (_root_.W2.Stream.observed ok e l.ended (.x 0) 0 f).2.2.loaded
  have eq : e.result u.bytes f = Q.spec ((u.bytes d).input r)
      (item.key B).1 (item.key B).2 f := congrFun ((u.bytes d).compute x) f
  rw [key] at eq
  exact read.trans eq

theorem sound (ok : Consistent (prefixAt u.bytes cold p k) X)
    (hit : Cell X k d r s t j f value) :
    wants B d r s t ∧ (Output.keys B d r)[j]? = some (s,t) ∧
    j < (Output.keys B d r).length ∧ Q.spec ((u.bytes d).input r) s t f = value := by
  obtain ⟨⟨_,a,key,rfl⟩,eq⟩ := (meaning ok).mp hit
  have w := a.eligible
  rw [key] at w
  exact ⟨w,a.source.trans (congrArg some key),a.address,eq⟩

theorem oneRow {i : Nat} {s' : S} {t' : Nat} (left : Has v k d r s t j)
    (right : Has v n d r s' t' i) : (s,t) = (s',t') ↔ j = i := by
  obtain ⟨x,a,key,rfl⟩ := left
  obtain ⟨y,b,other,rfl⟩ := right
  constructor
  · intro e
    rw [a.byKey b (key.trans (e.trans other.symm))]
  intro e
  exact key.symm.trans ((congrArg (Item.key B) (a.byRow b e)).trans other)

theorem keep {p' : Posting v} {Y' : Execution (Event p') Nat}
    (ok : Consistent (prefixAt u.bytes cold p k) X)
    (later : Consistent (prefixAt u.bytes cold p' n) Y') (le : k ≤ n)
    (hit : Cell X k d r s t j f value) : Cell Y' n d r s t j f value := by
  obtain ⟨_,val⟩ := (meaning ok).mp hit
  obtain ⟨e,lt,rfl,rfl,key,dest,_⟩ := hit
  exact (meaning later).mpr ⟨⟨_,(e.byTime n).mp (Nat.lt_of_lt_of_le lt le),
    key,congrArg (fun w => w.2.2) dest⟩,val⟩

theorem full (ok : Consistent (prefixAt u.bytes cold p k) X) (stop : v.Finished k) :
    Cell X k d r s t j f value ↔
      (Output.keys B d r)[j]? = some (s,t) ∧ Q.spec ((u.bytes d).input r) s t f = value := by
  constructor
  · intro hit
    have h := sound ok hit
    exact ⟨h.2.1,h.2.2.2⟩
  rintro ⟨atJ,val⟩
  have cut := atCut cold stop
  obtain ⟨item,a,row,_⟩ := ((cut.rows d r).rows j).mp (List.getElem?_eq_some_iff.mp atJ).choose
  have key := a.source
  rw [row,atJ] at key
  exact (meaning ok).mpr ⟨⟨item,a,(Option.some.inj key).symm,row⟩,val⟩

theorem publicCell (ok : Consistent (prefixAt u.bytes cold p k) X) (stop : v.Finished k) :
    (∃ j, Cell X k d r s t j f value) ↔
      wants B d r s t ∧ Q.spec ((u.bytes d).input r) s t f = value := by
  constructor
  · rintro ⟨_,hit⟩
    have h := sound ok hit
    exact ⟨h.1,h.2.2.2⟩
  rintro ⟨want,eq⟩
  obtain ⟨item,a,key,_⟩ := ((atCut cold stop).rows d r |>.delivery s t).mp want
  exact ⟨_,(meaning ok).mpr ⟨⟨item,a,key,rfl⟩,eq⟩⟩

#assert_proof_axioms meaning
#assert_proof_axioms sound
#assert_proof_axioms oneRow
#assert_proof_axioms keep
#assert_proof_axioms full
#assert_proof_axioms publicCell
end Q1.Progress.Output.Dispatch.Late.Night
