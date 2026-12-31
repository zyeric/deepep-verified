import DLayoutInput
import DLayoutRows
import RCJoint

/-!
Static controls for the actual two-source, two-channel launch.  Reader 7
gets every token, in both domains.  Source 1's original tokens 5 and 9
reuse RDMA slot 0 in channel 1.  Querying the latter must return row 19.
The merge position and copy time remain properties of the actual run.
-/
namespace Q1.Progress.Output.DLayout.Checks
open CommVerify.DeepEP.Normal
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

abbrev sample := RCJoint.launch

theorem routed : (seed sample).Routed :=
  routed7 sample (fun _ _ _ _ => rfl)

theorem positions (d : D) :
    Inverse.locate sample d 7 1 5 = some ⟨1,0,0,0⟩ ∧
    Inverse.locate sample d 7 1 9 = some ⟨1,4,4,4⟩ ∧
    Inverse.query sample d 7 1 5 = some 15 ∧
    Inverse.query sample d 7 1 9 = some 19 ∧
    Inverse.query sample d 7 1 9 ≠ some 4 ∧
    Inverse.query sample d 6 1 9 = none := by
  rcases two d with rfl | rfl <;> decide +kernel

def value (d : D) (s : S) (t : Nat) := Q.spec (((seed sample).bytes d).input 7) s t

theorem fields :
    value 0 1 9 (.x 7) = 33 ∧ value 1 1 9 (.x 7) = 33 ∧
    value 0 0 9 (.x 7) = 32 ∧ value 0 1 5 (.x 7) = 25 ∧
    value 0 1 9 .mask = 128 ∧ value 1 1 9 .domain = 1 ∧
    value 0 1 9 (.idx 0) = 1 ∧ value 1 1 9 (.idx 0) = Nvl.Pack.invalid ∧
    value 0 1 9 (.idx 1) = Nvl.Pack.invalid ∧ value 1 1 9 (.idx 1) = 1 ∧
    value 0 1 9 (.weight 0) = 1056964608 ∧ value 1 1 9 (.weight 0) = 0 ∧
    value 0 1 9 (.weight 1) = 0 ∧ value 1 1 9 (.weight 1) = 1056964609 := by
  decide +kernel

/-- An alternate, still legal, host input for the same rank selections. -/
def zeroX (B : Launch) : SharedInput B :=
  { seed B with
    data := fun s t b => if b < 1536 then 0 else seedData B s t b
    hidden := by
      intro s t lt b hb
      rw [ite_eq_left hb]
      decide
    top := by
      intro s t lt k hk
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      exact (seed B).top s t lt k hk }

def mixed (d : D) : Direct.Bytes sample d :=
  if d = 0 then (seed sample).bytes d else (zeroX sample).bytes d

theorem diverge :
    wants sample 0 7 1 9 ∧ wants sample 1 7 1 9 ∧
    ((mixed 0).input 7).data 1 9 (.x 7) = 33 ∧
    ((mixed 1).input 7).data 1 9 (.x 7) = 0 := by
  unfold wants
  decide +kernel

theorem noCommonInput : ¬ ∃ x : SharedInput sample, ∀ d, mixed d = x.bytes d := by
  rintro ⟨x,eq⟩
  have same := x.common 0 1 7 7 1 9 (.x 7) (by intro bad; contradiction)
  rw [← eq 0,← eq 1,diverge.2.2.1,diverge.2.2.2] at same
  contradiction

/-- The control model's finite launch length is not by itself a promise
of 32-bit prefix representability.  The proof is symbolic in the length. -/
def crowded (n : Nat) : Launch := {sample with length := fun _ => n}

theorem noWide (n : Nat) (wide : 2^31 ≤ n) (d : D) (ch : D → Chain.Channel) :
    ¬ Channels (crowded n) d ch := by
  intro h
  have count : (sourceKeys (crowded n) d 7 0).length = n := by
    have keep : ((List.range n).filter (fun t =>
        ((crowded n).mask 0 d t).val.testBit (7 : R).val)) = List.range n := by
      apply List.filter_eq_self.mpr
      intro t _
      change (128 : Nat).testBit 7 = true
      decide +kernel
    rw [sourceKeys,List.length_map]
    change ((List.range n).filter (fun t =>
      ((crowded n).mask 0 d t).val.testBit (7 : R).val)).length = n
    rw [keep,List.length_range]
  have bound := h.bound 7 0
  rw [count] at bound
  exact Nat.not_lt_of_ge wide bound

/-- A conditional client uses a supplied actual-channel index. It does
not construct channel histories or assume the row is present. -/
theorem last {v : Pair.Trace sample} {n : Nat} {d : D} {p : Safe.Plan}
    (h : Index v n d 7 p) :
    ∃ j : p.Event 7, ∃ e : Item, RowLink v n d 7 p e j ∧
      byKey v n d 7 p 1 9 = some j ∧ byRow v n d 7 p 19 = some j ∧
      e.key sample = (1,9) ∧ e.point.channel = 1 ∧ e.token = 4 ∧ e.ticket = 4 ∧
      e.row sample d 7 = 19 ∧
      ∀ m, m ≤ n → (byRow v m d 7 p 19 = some j ↔
        e.point.index < taken (v.channel 1) d 7 m) := by
  have yes : wants sample d 7 1 9 := by
    rcases two d with rfl | rfl
    · exact diverge.1
    · exact diverge.2.1
  obtain ⟨i,x,key,_⟩ := ((result h.aligned.cold h.aligned.done d 7).delivery 1 9).mp yes
  obtain ⟨j,z,_⟩ := h.items i x
  have atKey := z.matched.2.2.2.1.symm.trans key
  have loc := z.locate
  have ask := z.query
  rw [atKey] at loc ask
  have ids : Inverse.indices sample d 7 i = ⟨1,4,4,4⟩ :=
    Option.some.inj (loc.symm.trans (positions d).2.1)
  have row : p.row j = 19 := Option.some.inj (ask.symm.trans (positions d).2.2.2.1)
  have c : i.point.channel = 1 := congrArg Inverse.Indices.channel ids
  refine ⟨j,i,z,(byKey_iff h.aligned _ _ _).mpr atKey,(byRow_iff h.aligned _ _).mpr row,
    key,c,congrArg Inverse.Indices.token ids,congrArg Inverse.Indices.rdma ids,
    z.matched.2.2.2.2.trans row,?_⟩
  intro m le
  rw [h.rows m le,and_iff_right row]
  change j.2.val < taken (v.channel j.1) d 7 m ↔ _
  rw [← z.matched.2.1,← z.matched.1,c]

#assert_proof_axioms routed
#assert_proof_axioms positions
#assert_proof_axioms fields
#assert_proof_axioms diverge
#assert_proof_axioms noCommonInput
#assert_proof_axioms noWide
#assert_proof_axioms last
#print axioms noCommonInput
#print axioms noWide
#print axioms last
end Q1.Progress.Output.DLayout.Checks
