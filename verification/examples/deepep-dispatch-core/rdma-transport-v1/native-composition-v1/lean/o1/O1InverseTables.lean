import O1Inverse

/-! Expose the two select results. Neither the compressed RDMA index
nor the reader's source-local ordinal is the merged queue index. -/
namespace Q1.Progress.Output.Inverse
open N9.CoordinatorWindow (hits)
variable (a : Input) (d : D) (r : R) (s : S)

def first (t : Nat) :=
  NormalCombine.select (NormalCombine.notify (NormalCombine.rdma (masks a d s))) t

def second (q : Nat) :=
  NormalCombine.select (NormalCombine.notify (NormalCombine.nvl (masks a d s) r.val)) q

structure Indices where
  channel : D
  token : Nat
  rdma : Nat
  rank : Nat
  deriving DecidableEq, Repr

def locate (B : Launch) (d : D) (r : R) (s : S) (t : Nat) : Option Indices :=
  let c := channel B s t
  let x := offset B s t
  (first (B.slice c) d s x).bind fun q =>
    (second (B.slice c) d r s q).map fun j => ⟨c,x,q,j⟩

theorem locate_row (B : Launch) (d : D) (r : R) (s : S) (t : Nat) :
    ((locate B d r s t).map fun u => base B d r s u.channel + u.rank) = query B d r s t := by
  let c := channel B s t
  let a := B.slice c
  let x := offset B s t
  change ((first a d s x).bind fun q =>
    (second a d r s q).map fun j => Indices.mk c x q j).map _ =
    ((first a d s x).bind fun q => (second a d r s q).bind fun j => some (base B d r s c+j))
  cases first a d s x with
  | none => rfl
  | some q =>
    simp only [Option.bind_some]
    cases second a d r s q <;> rfl

variable {a d r s} {t q : Nat} {B : Launch} {v : Pair.Trace B} {n : Nat} {e : Item}

theorem first_eq :
    first a d s t = if t ∈ a.tokens d s then some (a.ticket d s t) else none := by
  by_cases lt : t < a.count s
  · let pre := (List.range t).map (a.flags s d)
    let post := ((List.range (a.count s)).drop (t+1)).map (a.flags s d)
    have len : (pre.map NormalCombine.present).length = t := by simp [pre]
    have m : masks a d s = pre ++ a.flags s d t :: post := by
      rw [masks,splitAtToken lt,List.map_append,List.map_cons]
    have cell := NormalCombine.lookup (pre.map NormalCombine.present)
      (post.map NormalCombine.present) (NormalCombine.present (a.flags s d t))
    rw [len,NormalCombine.count_map] at cell
    rw [first,NormalCombine.rdma,m,List.map_append,List.map_cons,cell]
    by_cases hit : t ∈ a.tokens d s
    · have nz := ((a.mem d s t).mp hit).2
      have val := congrArg List.length (takeTicket hit)
      have le : a.ticket d s t ≤ (a.tokens d s).length := Nat.le_of_lt (a.ticket_lt hit)
      rw [List.length_take,Nat.min_eq_left le] at val
      rw [ite_eq_left hit,ite_eq_left (show NormalCombine.present (a.flags s d t) = true from
        bne_iff_ne.mpr nz)]
      simpa [pre,NormalCombine.present,List.filter_map,Function.comp_def] using congrArg some val.symm
    · have z : a.flags s d t = 0 := by
        apply Classical.byContradiction
        intro ne
        exact hit ((a.mem _ _ _).mpr ⟨lt,ne⟩)
      simp [z,NormalCombine.present,hit]
  · have absent : t ∉ a.tokens d s := fun h => lt ((a.mem _ _ _).mp h).1
    have past : (NormalCombine.notify (NormalCombine.rdma (masks a d s))).length ≤ t := by
      simpa [NormalCombine.notify,NormalCombine.scan_length,NormalCombine.rdma,masks]
        using Nat.le_of_not_gt lt
    rw [ite_eq_right absent,first,NormalCombine.select,List.getElem?_eq_none past]
    rfl

theorem first_hit (h : t ∈ a.tokens d s) (eq : a.ticket d s t = q) :
    first a d s t = some q := by rw [first_eq,ite_eq_left h,eq]

theorem second_eq (h : t ∈ a.tokens d s) (eq : a.ticket d s t = q) (r : R) :
    second a d r s q =
      if (a.cfg d r).routed s q then some (hits (a.cfg d r) s q) else none := by
  have z : NormalCombine.reverseRow (masks a d s) r.val 0 t = second a d r s q := by
    change ((first a d s t).bind fun i => (second a d r s i).bind fun j => some (0+j)) = _
    rw [first_hit h eq,Option.bind_some]
    cases second a d r s q <;> simp
  have act := a.routed r h
  rw [eq] at act
  rw [← z,reverse ((a.mem _ _ _).mp h).1,act,rank h eq r,Nat.zero_add]

def indices (B : Launch) (d : D) (r : R) (e : Item) : Indices :=
  ⟨e.point.channel,e.token,e.ticket,hits ((B.slice e.point.channel).cfg d r) e.source e.ticket⟩

theorem actual (h : Actual v d r n e) :
    locate B d r (e.key B).1 (e.key B).2 = some (indices B d r e) := by
  have c : channel B (e.key B).1 (e.key B).2 = e.point.channel := by
    have f := side h.member
    simp only [channel,Item.key,f]
    rcases two e.point.channel with eq|eq <;> simp [eq]
  have x : offset B (e.key B).1 (e.key B).2 = e.token := by
    rw [offset,c]
    simp [Item.key]
  simp only [locate,c,x]
  change ((first (B.slice e.point.channel) d e.source e.token).bind fun q =>
    (second (B.slice e.point.channel) d r e.source q).map fun j => Indices.mk e.point.channel e.token q j) = _
  rw [first_hit h.member h.locate,Option.bind_some,second_eq h.member h.locate,
    ite_eq_left h.action.hit]
  rfl

#assert_proof_axioms first_eq
#assert_proof_axioms second_eq
#assert_proof_axioms locate_row
#assert_proof_axioms actual
end Q1.Progress.Output.Inverse
