import F2Unique

/-! Reconstruct the specific release site on each branch of a paid
round. A true flag points to a retirement store. An active vote points
to a positive report store. The two sources may be arbitrarily stale. -/
namespace ForwardCredit
open CommVerify CommVerify.Readers

variable {n : Nat} {g : Spec n} {s t : State n} {fs : List (Frame n)}
  {r : Fin n} {k m : Nat} {op : Action n} {w : Warp}

private theorem retiredHere (valid : Valid g) (run : Reached g s)
    (edge : Step g s op t) (fresh : ¬ s.book.cell.retired r = true)
    (now : t.book.cell.retired r = true) :
    op = .reader r (.retire (g.lane r).owner) ∧ (s.atRow g r).reported = g.count ∧
    (s.atRow g r).safe = g.count := by
  have inv := invariant valid run
  have old : (s.atRow g r).retired ≠ true := fun yes =>
    fresh ((inv.aligned r).retired.trans yes)
  have new := ((invariant valid (run.step ⟨_,edge⟩)).aligned r).retired.symm.trans now
  cases edge with
  | @reader i e u step load =>
    by_cases same : r = i
    · subst i
      have next : (view g.key.source u).retired = true := by
        simpa [State.forward,State.atRow] using new
      have mapped : Change (g.lane r) g.key.source (s.atRow g r) e (view g.key.source u) :=
        project (valid.well r) (inv.localRun r) step _
      obtain ⟨_,_,lo,mid,hi,pub,tot,_⟩ := inv.bounds r
      generalize s.atRow g r = v at *
      generalize view g.key.source u = z at *
      cases mapped with
      | retire _ _ last =>
        rw [valid.lengths] at last
        exact ⟨rfl,last,by omega⟩
      | _ => exact False.elim (old next)
    exact False.elim (old (by simpa [State.forward,State.atRow,same] using new))
  | _ => exact False.elim (old new)

/-- This is an actual occurrence in the full interleaving. The earlier
per-source report and the terminal publication are checked separately
by retired and Nvl.finalRows. -/
theorem retireAt (valid : Valid g) (run : Run g s fs) (bit : s.book.cell.retired r = true) :
    ∃ a : Fin fs.length, (fs.get a).action = .reader r (.retire (g.lane r).owner) ∧
      ((fs.get a).before.atRow g r).reported = g.count ∧
      ((fs.get a).before.atRow g r).safe = g.count := by
  obtain ⟨a,lo,hi⟩ := firstCross run (fun z => z.book.cell.retired r = true) (by simp [initial]) bit
  exact ⟨a,retiredHere valid (run.before_at a).reachable (run.edge_at a) lo hi⟩

inductive Signal (g : Spec n) (r : Fin n) : Nat → Action n → Action n → Prop
  | head (value : Nat) (pos : 0 < value) : Signal g r value
      (.reader r (.batchStore ((g.lane r).owner.report g.key.source) value))
      (.coord (.head r value))
  | flag : Signal g r g.count (.reader r (.retire (g.lane r).owner))
      (.coord (.flag r true))

theorem sourceSite (valid : Valid g) (run : Run g s fs) {j : Fin fs.length}
    (vote : Vote g fs r m k j) :
    ∃ a : Fin fs.length, a.val < j.val ∧
      Signal g r k (fs.get a).action (fs.get j).action ∧
      ((fs.get a).before.atRow g r).safe = k := by
  have lift (a : Fin (fs.take j.val).length)
      (paired : Signal g r k ((fs.take j.val).get a).action (fs.get j).action)
      (safe : (((fs.take j.val).get a).before.atRow g r).safe = k) :
      ∃ b : Fin fs.length, b.val < j.val ∧
        Signal g r k (fs.get b).action (fs.get j).action ∧
        ((fs.get b).before.atRow g r).safe = k := by
    have small := Nat.lt_of_lt_of_le a.isLt (show (fs.take j.val).length ≤ j.val by simp)
    exact ⟨⟨a.val,Nat.lt_trans small j.isLt⟩,small,by
      simpa [List.get_eq_getElem] using And.intro paired safe⟩
  rcases vote.choice with head|⟨flag,bit,rfl⟩
  · obtain ⟨a,store,safe,_,lt,_⟩ := vote.source
    exact lift a (by rw [store,head]; exact .head _ (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)) safe
  obtain ⟨a,retire,_,last⟩ := retireAt valid (run.before_at j) bit
  exact lift a (by rw [retire,flag]; exact .flag) last

structure RowLink (g : Spec n) (fs : List (Frame n)) (r : Fin n) (paid : Nat)
    (a b j : Fin fs.length) (k : Nat) : Prop where
  slots : a.val < b.val ∧ b.val < j.val
  sameScan : ∀ u : Fin fs.length, b.val < u.val → u.val < j.val →
    (fs.get u).action ≠ .coord .close
  pair : Signal g r k (fs.get a).action (fs.get b).action
  limit : paid ≤ k
  ready : ((fs.get a).before.atRow g r).safe = k

theorem rowLink (valid : Valid g) (run : Run g s fs) {j : Fin fs.length}
    {b : Fin (fs.take j.val).length} (v : Vote g (fs.take j.val) r m k b) :
    ∃ a l, RowLink g fs r m a l j k := by
  obtain ⟨u,lt,tag,eq⟩ := sourceSite valid (run.before_at j) v
  have small : b.val < j.val := Nat.lt_of_lt_of_le b.isLt (by simp)
  let a : Fin fs.length := ⟨u.val,Nat.lt_trans lt (Nat.lt_trans small j.isLt)⟩
  let l : Fin fs.length := ⟨b.val,Nat.lt_trans small j.isLt⟩
  have fromA : (fs.take j.val).get u = fs.get a := by simp [a,List.get_eq_getElem]
  have fromL : (fs.take j.val).get b = fs.get l := by simp [l,List.get_eq_getElem]
  rw [fromA,fromL] at tag
  rw [fromA] at eq
  refine ⟨a,l,⟨lt,small⟩,?_,tag,v.covers,eq⟩
  intro z before after
  have inside : z.val < (fs.take j.val).length := by
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt j.isLt)]
    exact after
  have mem : fs.get z ∈ fs.take j.val := by
    simpa [List.get_eq_getElem] using List.get_mem (fs.take j.val) (⟨z.val,inside⟩ : Fin _)
  apply v.current _ mem
  rw [fromL,timeAt run l,timeAt run z]
  exact before

theorem linked (valid : Valid g) (run : Run g s fs) (pos : 0 < s.observed w) :
    ∃ x a b c, Origin g fs w (s.cache w) x a b c ∧
      ∀ r, ∃ j l k, RowLink g fs r x.post.head j l a k := by
  obtain ⟨x,a,b,c,source⟩ := origin valid run pos
  have issued := run.edge_at a
  rw [source.commit] at issued
  have adv := ((History.valid valid.positive (history valid (run.before_at b))).saved
    x source.fromIssue).advances
  rw [source.pre,source.post] at adv
  refine ⟨x,a,b,c,source,?_⟩
  intro r
  obtain ⟨k,j,v⟩ := (payment valid (run.before_at a) issued adv).2 r
  obtain ⟨u,l,link⟩ := rowLink valid run v
  rw [source.post]
  exact ⟨u,l,k,link⟩

theorem earlyUse (valid : Valid g) (run : Run g s fs) {j a b z : Fin fs.length}
    (link : RowLink g fs r m a b j k) {q : Nat} {kind : Use}
    (use : Named g r q kind (fs.get z).action) (below : q < m) :
    z.val < a.val := by
  have need := (actionChange valid (run.before_at z).reachable (run.edge_at z) use).1
  obtain ⟨i,lt,found⟩ := (binding valid).find_before run a (reader:=r) (kind:=kind)
    (old:=q) need (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le below link.limit)
      (Nat.le_trans (Nat.le_of_eq link.ready.symm) (View.lower _ _)))
  have same := unique valid run use (Occurred.named found)
  rwa [same]

#assert_proof_axioms retireAt
#assert_proof_axioms sourceSite
#assert_proof_axioms linked
#assert_proof_axioms earlyUse
end ForwardCredit
