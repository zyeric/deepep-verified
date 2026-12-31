import DLiveOutput

/-! A second interpretation of the same full graph. All landing, NVL and
tile addresses and events (including their RF and generations) are the
cell provider's. An active output is the actual device store and its
read is the actual host sample. An inactive address stays in the
provider's range, with a proof that it has no noninitial stores.
Neither the device fetch nor the provider's original fetch is removed. -/
namespace Q1.Progress.Output.Dispatch.Live
open CommVerify.DeepEP.Normal CommVerify.EventGraph
open Stack (output)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g} {d : D}
    (o : Observers z) (m : Direct.Map v d n g.E g.A)

def addr (z : DeviceView v n u g) (m : Direct.Map v d n g.E g.A) : Direct.Cell → g.A
  | .output r k f => if k < (Output.keys B d r).length then
      (output z d).addr (.output r k f) else m.addr (.output r k f)
  | c => m.addr c

def mapping : Direct.Map v d n g.E g.A where
  addr := addr z m
  write c t := match c with
    | .output r k f => (output z d).write (.output r k f) t
    | _ => m.write c t
  read x t := match t with
    | .output f => DHost.sample (o.host d) x f
    | _ => m.read x t

theorem shares (x : Direct.Row v d n) (f : F) :
    (mapping o m).addr (Direct.cell x (.output f)) =
      (output z d).addr (Direct.cell x (.output f)) :=
  ite_eq_left x.actual.address

theorem placed (sep : Unique z d) (apart : Apart z d m)
    (h : Direct.Binding v n (u.bytes d) g.p g.x m) (r s : R) (k l : Nat) (f a : F)
    (eq : (mapping o m).addr (.output r k f) = (mapping o m).addr (.output s l a)) :
    r = s ∧ k = l ∧ f = a := by
  change addr z m (.output r k f) = addr z m (.output s l a) at eq
  rw [addr,addr] at eq
  split at eq <;> split at eq
  · exact sep r s k l f a (by assumption) (by assumption) eq
  · exact (apart r k f s l a (by assumption) eq).elim
  · exact (apart s l a r k f (by assumption) eq.symm).elim
  · exact h.cells.unique r s k l f a eq

theorem inactive (h : Direct.Binding v n (u.bytes d) g.p g.x m)
    {r : R} {k : Nat} {f : F} {w : g.E} (outside : ¬ k < (Output.keys B d r).length)
    (wr : g.p.access w = .write) (loc : g.p.address w = m.addr (.output r k f)) :
    g.p.initializes w := by
  rcases h.cells.writers r k f w wr loc with init|⟨x,a,eq⟩
  · exact init
  · subst w
    obtain ⟨same,pos,_⟩ := h.cells.unique r x.r k (x.item.row B d x.r) f a
      (loc.symm.trans ((h.prefix x).written a))
    exact (outside (by rw [same,pos]; exact x.actual.address)).elim

theorem writers (cut : Cut v n) (h : Direct.Binding v n (u.bytes d) g.p g.x m)
    (r : R) (k : Nat) (f : F) (w : g.E) (wr : g.p.access w = .write)
    (loc : g.p.address w = (mapping o m).addr (.output r k f)) :
    g.p.initializes w ∨ ∃ y a, w = (mapping o m).writer y (.output a) := by
  change g.p.address w = addr z m (.output r k f) at loc
  rw [addr] at loc
  split at loc
  · exact cover z cut (by assumption) wr loc
  · exact .inl (inactive m h (by assumption) wr loc)

#assert_proof_axioms placed
#assert_proof_axioms inactive
#assert_proof_axioms writers
#print axioms writers
end Q1.Progress.Output.Dispatch.Live
