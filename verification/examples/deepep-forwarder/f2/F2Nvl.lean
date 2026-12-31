import F2Rows
import F2Port
import ForwarderBatchNvl
import DeepEPTwoTarget

namespace ForwardCredit.Nvl
open N9.ForwarderBatch
open DeepEPTwoTarget

variable {cfg : Inputs} {s t : N9.ForwarderBatch.State} {e : Event} {src : Source}

def hits (cfg : Inputs) (src : Source) (i : Nat) :=
  (selectedInputs i (cfg.routed src)).length

def rows (cfg : Inputs) := hits cfg 0 (cfg.total 0) + hits cfg 1 (cfg.total 1)

def count (cfg : Inputs) (src : Source) (s : N9.ForwarderBatch.State) :=
  hits cfg src (view src s).copied

def inc (src : Source) : Event → Nat
  | .copyToNvl col _ _ => if src = col then 1 else 0
  | _ => 0

theorem successor (cfg : Inputs) (src : Source) (i : Nat) :
    hits cfg src (i+1) = hits cfg src i + (cfg.routed src i).toNat := by
  cases h : cfg.routed src i <;> simp [hits,selectedInputs,List.range_succ,h]

theorem bounded {a b : Nat} (cfg : Inputs) (src : Source) (h : a ≤ b) :
    hits cfg src a ≤ hits cfg src b := by
  have cut : List.range b = List.range a ++ (List.range (b-a)).map (a + ·) := by
    rw [←List.range_add,Nat.add_sub_of_le h]
  simp [hits,selectedInputs,cut]

private theorem same {v w : View} (change : Change cfg src v e w) (zero : inc src e = 0) :
    hits cfg src w.copied = hits cfg src v.copied := by
  cases change with
  | skip ph off => simp [View.copied,ph,successor,off]
  | wait ph | inspect ph => simp [View.copied,ph]
  | copy => simp [inc] at zero
  | _ => rfl

theorem counted (well : cfg.wellFormed) (run : N9.ForwarderBatch.Reached cfg s)
    (edge : N9.ForwarderBatch.Step cfg s e t) (src : Source) :
    count cfg src t = count cfg src s + inc src e := by
  by_cases z : inc src e = 0
  · rw [z,Nat.add_zero]
    exact same (project well run edge src) z
  cases edge with
  | @copy b ph on =>
    simp [inc] at z
    subst src
    simp [inc,count,view,View.copied,State.selected,Batch.select,ph,successor,on]
  | _ => simp [inc] at z

theorem total (well : cfg.wellFormed) (run : N9.ForwarderBatch.Reached cfg s) :
    s.nvlTail = count cfg 0 s + count cfg 1 s := by
  induction run with
  | initial => rfl
  | @step a b prior edge ih =>
    obtain ⟨event,edge⟩ := edge
    have plus : b.nvlTail = a.nvlTail + inc 0 event + inc 1 event := by
      cases edge with
      | @copy k _ _ =>
        have casesSrc := (by decide : ∀ x : Source, x = 0 ∨ x = 1) k.source
        rcases casesSrc with eq|eq <;> simp [State.selected,inc,eq]
      | _ => rfl
    rw [counted well prior edge,counted well prior edge,plus,ih]
    omega

theorem upper (well : cfg.wellFormed) (run : N9.ForwarderBatch.Reached cfg s) :
    s.nvlTail ≤ rows cfg := by
  have inv := reached_invariant run
  have each (src : Source) : count cfg src s ≤ hits cfg src (cfg.total src) := by
    have hi := (localBounds run (src:=src) (published:=cfg.total src)
      ⟨inv.tailBound src,inv.headBound src⟩).2.2
    apply bounded
    have le : (view src s).copied ≤ (view src s).inspected := by
      cases h : (view src s).phase <;> simp [View.copied,View.inspected,h]
    exact Nat.le_trans le hi
  rw [total well run]
  exact Nat.add_le_add (each 0) (each 1)

theorem published (well : cfg.wellFormed) (run : N9.ForwarderBatch.Reached cfg s) :
    s.nvlHead ≤ s.nvlPublished ∧ s.nvlPublished ≤ s.nvlTail ∧ s.nvlTail ≤ rows cfg := by
  obtain ⟨head,room⟩ := reached_nvl_bounds run well.2.1
  refine ⟨head,?_,upper well run⟩
  cases h : s.phase <;> simp only [h] at room
  all_goals first
    | exact Nat.le_of_eq room.symm
    | exact Nat.le_of_eq room.1.symm
    | exact room.1
    | have eq : s.nvlTail = s.nvlPublished + _ := room.1.1; omega

theorem finalRows (well : cfg.wellFormed) {xs : List N9.ForwarderBatch.Frame}
    (run : N9.ForwarderBatch.Run cfg s xs) (ended : s.retiredBit = true) :
    s.nvlPublished = rows cfg ∧ ∀ col, s.reportValue col = cfg.total col := by
  have bit := (reached_invariant run.reachable).retired.mp ended
  obtain ⟨_,_,_,_,_,cuts⟩ := retirement_cut run well bit
  have eq : ∀ col, s.reportValue col = cfg.total col := fun col => (cuts col).2.2.2
  refine ⟨?_,eq⟩
  have done : s.nvlTail = s.nvlPublished := by
    simpa [bit] using (reached_nvl_bounds run.reachable well.2.1).2
  have last (col : Source) : s.rdmaHead col = cfg.total col := by
    exact (ForwardCredit.reportValue run.reachable col).symm.trans (eq col)
  rw [←done,total well run.reachable]
  simp [rows,count,view,View.copied,bit,last]

#assert_proof_axioms total
#assert_proof_axioms upper
#assert_proof_axioms published
#assert_proof_axioms finalRows
end ForwardCredit.Nvl
