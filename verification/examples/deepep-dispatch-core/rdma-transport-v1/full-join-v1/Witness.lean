import Instance

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Witness
open CommVerify.EventGraph Prehead

-- Synthetic EventGraph only. A five-ticket local execution with a
-- cross-lane head publication, eight distinct readers, one two-ticket grant and
-- reuse of the address inspected at ticket zero. This tests satisfiability,
-- not extraction of an execution from the device trace.
-- The projection uses a numerical topological order. PC step k has
-- 32 * 8 sites. Head releases occupy 2412..2419, their reads 2424..2431.
-- The credit 2474 is read at 2475. Sites 2476/2477 are the local handoff.
-- The write 2514 replaces the initial value of cell 0. All otherwise
-- unused sites are padded as reads. No claim about physical timing.
def rf (i : Nat) : Nat :=
  if 2412 ≤ i ∧ i < 2420 then i
  else if 2424 ≤ i ∧ i < 2432 then i - 12
  else if i = 2474 ∨ i = 2475 then 2474
  else if i < 2514 then 0 else 2514

def prog : Program Nat Nat Nat where
  access i := if i = rf i then .write else .read
  address i := if rf i = 2514 then 0 else rf i
  writeValue i := if i = 0 then 0 else 2
  programOrder i j := i < j ∧
    (i % 256 = j % 256 ∨ (2424 ≤ i ∧ i < 2432 ∧ j = 2474) ∨
      (i = 2475 ∧ j = 2476) ∨ (i = 2477 ∧ j = 2514))
  release _ := True
  acquire _ := True
  scopeCompatible _ _ := True
  initializes i := i = 0

def graph : Execution Nat Nat where
  readsFrom := rf
  readValue i := prog.writeValue (rf i)
  coherence i j := i = 0 ∧ j = 2514
  cause i j := i < j

theorem source (i : Nat) : rf (rf i) = rf i ∧ rf i ≤ i ∧ (rf i = 0 → i < 2514) := by
  have pick : rf i = 0 ∨ (2412 ≤ rf i ∧ rf i < 2420) ∨ rf i = 2474 ∨ rf i = 2514 := by
    unfold rf; (repeat' split) <;> omega
  refine ⟨?_,by unfold rf; (repeat' split) <;> omega⟩
  generalize rf i = j at *
  unfold rf; (repeat' split) <;> omega

theorem ok : Consistent prog graph := by
  constructor
  · intro i _; simp [prog,graph,(source i).1]
  · intro i _; simp [prog,graph,(source i).1]
  · intro _ _; rfl
  · intro _ _ po; exact po.1
  · intro i rd _ _ _
    simp [prog] at rd
    exact Nat.lt_of_le_of_ne (source i).2.1 (Ne.symm rd)
  · exact Nat.lt_trans
  · exact Nat.lt_irrefl
  · rintro _ _ ⟨rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩
  · simp [graph]; omega
  · simp [graph]
  · intro i j wi wj same ne
    simp [prog] at wi wj same
    simp [graph]; (repeat' split at same) <;> omega
  · intro i j wi wj same lt
    simp [prog,graph] at wi wj same lt ⊢
    (repeat' split at same) <;> omega
  · intro i j wi wj same ini later
    simp [prog,graph] at wi wj same ini later ⊢
    (repeat' split at same) <;> omega
  · intro i j lt comm
    cases comm with
    | readsFrom _ => exact Nat.not_lt_of_le (source i).2.1 lt
    | fromRead _ co =>
      exact Nat.lt_asymm ((source j).2.2 co.1) (co.2 ▸ lt)

def heads := [0,0,0,0,2]
def bits : Offers := expand [[true,false],[false,false,false]]
def pc (r : Peer) (i : Lane) (k : Nat) := 256*k + 8*i.val + r.val + 100

def forward : Forward (columnsOf heads) prog graph where
  owner := 1
  offers _ := bits
  length _ := rfl
  atPC := pc
  po := by
    intro r i a b _ _ earlier
    exact ⟨by unfold pc; omega,.inl (by unfold pc; omega)⟩
  sync := by
    intro r v _ j nz
    have diff : j.val ≠ 0 := fun eq => nz (Fin.ext eq.symm)
    simp [graph,pc]; omega
  payload r q u := (traces bits 0).flatten[q]? = some true ∧ u = 700 + r.val
  maskRead := by
    intro r q _
    simp [prog,pc,rf]
    (repeat' split) <;> omega
  issued r q hit := ⟨_, hit,rfl⟩
  generation _ q := q
  tx r _ := 800 + r.val
  observed _ q := q
  serviced := by
    rintro r q _ ⟨hit,rfl⟩
    exact ⟨hit,by simp [graph]⟩
  waited := by intro r q _; simp [graph,pc]; omega

#assert_proof_axioms ok
#assert_proof_axioms forward

def reportList : Reports := [(2,List.replicate 8 (some 2))]
def grants := entries reportList
def decision := operands reportList
def sample : Entry := (0,2,2)
def ret : Return (columnsOf heads) grants prog graph where
  credit := 2474
  issue _ := 2474
  replace _ := 2514
  writers := by
    intro w wr cell
    right
    refine ⟨sample,by decide,?_,?_⟩ <;>
      simp [prog,sample] at wr cell ⊢ <;> (repeat' split at *) <;> omega
  released := by intros; trivial
  poll _ := 2475
  sampled := by
    intro a j nz
    have positive : ∀ i : Fin ((columnsOf heads).rows 0).length,
        ((columnsOf heads).rows 0)[i].head ≠ 0 → ((columnsOf heads).rows 0)[i].head = 2 := by decide +kernel
    exact ⟨rfl,rfl,trivial,(positive j nz).symm,
      .localWrite 2476 2477 (by simp [prog]) (.inr (by simp [graph])) (by simp [prog]) rfl⟩
  system := by intros; trivial

def shared : Shared prog graph forward ret decision where
  cell r head := if head then 2412+r.val else 4000+r.val
  load _ r := 2424 + r.val
  reads := by
    intro x hx r
    have eq : x = sample := List.mem_singleton.mp hx
    subst x
    revert r
    simp only [prog,ret,graph]; decide +kernel
  writers := by
    intro r kind w wr cell
    right
    cases kind
    · simp [prog] at wr cell
      rw [← wr] at cell
      (repeat' split at cell) <;> (unfold rf at wr; (repeat' split at wr) <;> omega)
    · refine ⟨some 2,rfl,?_,?_⟩
      · change w = 256*9+8*1+r.val+100
        simp [prog] at wr cell; (repeat' split at cell) <;> omega
      · simp [prog,encoded] at wr cell ⊢; (repeat' split at cell) <;> omega
  release := by intros; trivial
  cta := by intros; trivial

def rows := List.replicate 8 [[true,false],[false,false,false]]

theorem nonvacuous : Protected ret forward := by
  have okFit : Fits heads reportList rows := by decide +kernel
  exact prove okFit forward ret shared (by
    funext r
    have word : ∀ i : Peer, rows[i.val]? = some [[true,false],[false,false,false]] := by decide +kernel
    simp [peerRanges,word,forward,bits]) ok

-- Exercise the conclusion on a real member of each antecedent set.
theorem used : graph.cause 700 2514 ∧ prog.access 2514 = .write ∧
    graph.readsFrom 700 ≠ 2514 ∧ prog.address 700 = prog.address 2514 := by
  have hit : forward.actual 0 0 700 := .inr ⟨rfl,rfl⟩
  have out := nonvacuous 0 0 0 ⟨4,by decide⟩ (by decide) (by decide) 700 hit
  exact ⟨out.1,out.2.1,out.2.2 rfl,rfl⟩

#assert_proof_axioms nonvacuous
#assert_proof_axioms used
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Witness
