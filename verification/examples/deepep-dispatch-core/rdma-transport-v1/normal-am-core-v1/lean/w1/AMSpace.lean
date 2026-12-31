import AMCode

/-! Recover a symbolic owner for every *reached* key directly from the
canonical sparse product. No device address uniqueness assumption. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

abbrev Zone := D ⊕ EveningC.Reference.Addr

def Key.zone : Key → Zone
  | .rdma d c src j f => .inr (.old d (.rdma c src j f))
  | .buffer d c r f => .inr (.buffer d c r f)
  | .nvl d c r j f => .inr (.old d (.nvl c r j f))
  | .tile d c r w => .inr (.old d (.tile c r w))
  | .output d _ _ _ => .inl d

theorem zone_iff (x y : Key) (e : x.zone = y.zone) :
    x = y ∨ ∃ d r r' j j' f f', x = .output d r j f ∧ y = .output d r' j' f' := by
  cases x <;> cases y <;> simp only [Key.zone,Sum.inl.injEq,Sum.inr.injEq,
    EveningC.Reference.Addr.old.injEq,EveningC.Reference.Addr.buffer.injEq,
    Direct.Cell.rdma.injEq,Direct.Cell.nvl.injEq,Direct.Cell.tile.injEq,
    reduceCtorEq,and_false] at e
  all_goals try contradiction
  all_goals first
    | (obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e; exact .inl rfl)
    | (obtain ⟨rfl,rfl,rfl,rfl⟩ := e; exact .inl rfl)
    | (subst_vars; right; exact ⟨_,_,_,_,_,_,_,rfl,rfl⟩)

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}

theorem fromZone (s : Source v n u) (tag : s.g.A → Option Zone)
    (recover : ∀ x : Key, x.reached v n → tag (x.provider s) = some x.zone) : Separates s := by
  intro x y a b eq
  have own := (recover x a).symm.trans ((congrArg tag eq).trans (recover y b))
  rcases zone_iff x y (Option.some.inj own) with done|⟨d,r,r',j,j',f,f',rfl,rfl⟩
  · exact done
  obtain ⟨rfl,rfl,rfl⟩ := (s.bindings d).cells.unique r r' j j' f f' eq
  rfl

variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "z0" => W2.Rise.model u fit h done

def recoverZone : (z0).source.g.A → Option Zone
  | ⟨true,a⟩ => some (.inr a)
  | ⟨false,some (some a)⟩ => some (.inl (W2PO.Sparse.key a.1).1)
  | _ => none

theorem outputZone {d : D} (x : Direct.Row v d n) (f : F) :
    recoverZone u fit h done (((z0).source.m d).addr (Direct.cell x (.output f))) =
      some (.inl d) := by
  let view := (z0).placed.view (rings u h done fit)
  have walk := DLayout.aligned (u.bytes d) (view.controls d).layout h.cold
    done.complete (view.controls d).votes
  obtain ⟨j,_,atJ⟩ := Capture.locate walk x
  have loc := ((view.port d).capture.locations (x := x) atJ f).1
  have eq := ((z0).shares d x f).trans loc
  rw [eq]
  rfl

theorem canonicalSep : Separates (z0).source := by
  apply fromZone _ (recoverZone u fit h done)
  intro x seen
  cases x with
  | output d r k f =>
    obtain ⟨a,rfl,rfl⟩ := seen
    exact outputZone u fit h done a f
  | _ => rfl

#assert_proof_axioms zone_iff
#assert_proof_axioms fromZone
#assert_proof_axioms outputZone
#assert_proof_axioms canonicalSep
#print axioms canonicalSep
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
