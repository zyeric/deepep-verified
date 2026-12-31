import PackProbe
import PackSigned

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Trace
open CommVerify.EventGraph Prehead Pack Check

-- Channel 0, destination domain 1, reader 7. Both active ranks send
-- their entire first channel in ticket order. Other channels have
-- different row offsets and are deliberately not folded into this one.
def base (s : Fin 2) : Nat := 128*s.val
def ids : Tokens := List.ofFn (fun q : Fin 64 => (⟨q.val,by omega⟩ : Fin 128))

abbrev Bank := Fin 2 → Nat → Fin 4 → Nat × Nat
def four {α : Type} (a b c d : α) (k : Fin 4) :=
  if k.val = 0 then a else if k.val = 1 then b else if k.val = 2 then c else d

def bank (l r : List (Fin 4 → Nat × Nat)) : Bank :=
  fun s t => ((if s = 0 then l else r)[t]?).getD (fun _ => (0,0))

-- The source table is indexed by (source, original token, slot).
-- The observations below are indexed by the merged NVL position.
structure Extra where
  token : Nat
  sender : Nat
  sentTag : Nat
  sentMask : Nat
  seenMask : Nat
  outSource : Nat
  outMask : Nat
  lanes : Nat
  joined : Nat
  slot : Fin 4 → Probe

def old (js : Jobs) (j : Nat) := js[j-4]?.getD (0,0)

def item (src : Bank) (js : Jobs) (j : Nat) (z : Fin 2 × Nat) (u : Extra) :=
  z.2 < 64 ∧ u.token = z.2 ∧ u.sender = z.1.val ∧
  u.sentTag = mark 0 (tok ids ids) z ∧ u.sentMask = 128 ∧
  u.seenMask = u.sentMask ∧ u.outSource = u.sender ∧ u.outMask = u.sentMask ∧
  u.lanes = 15 ∧ u.joined = 4294967295 ∧
  ∀ k, let v := u.slot k
    v.rank = 15 ∧ v.check = true ∧ (v.id,v.w) = src z.1 u.token k ∧
    (4 ≤ z.2 → v.aw ≠ (src z.1 (z.2-4) k).2) ∧
    (4 ≤ j → v.aw ≠ (src (old js j).1 (old js j).2 k).2)

instance (src : Bank) (js : Jobs) (j : Nat) (z : Fin 2 × Nat) (u : Extra) :
    Decidable (item src js j z u) := by unfold item; infer_instance

def sequenced (src : Bank) (js : Jobs) (us : List Extra) :=
  js.length = us.length ∧
    ∀ z ∈ (js.zip us).zipIdx, item src js z.2 z.1.1 z.1.2

instance (src : Bank) (js : Jobs) (us : List Extra) : Decidable (sequenced src js us) := by
  unfold sequenced; infer_instance

theorem row {src : Bank} {js : Jobs} {us : List Extra}
    (h : sequenced src js us) (j : Nat) (hj : j < js.length) :
    item src js j js[j] (us[j]'(h.1 ▸ hj)) := by
  have hu : j < us.length := h.1 ▸ hj
  apply h.2 ((js[j],us[j]),j)
  exact List.mem_iff_getElem?.mpr ⟨j,by
    rw [List.getElem?_eq_getElem (by simp; omega),List.getElem_zipIdx,List.getElem_zip,Nat.zero_add]⟩

theorem inject : Admissions (tok ids ids) (size ids ids) := by decide +kernel
theorem identity (s : Fin 2) (q : Nat) (hq : q < 64) : (tok ids ids s q).val = q := by
  have small : q < ids.length := by simpa only [ids,List.length_ofFn] using hq
  simp only [tok,ite_self,List.getElem?_eq_getElem small,Option.getD_some]
  exact congrArg Fin.val (List.getElem_ofFn (f:=fun t : Fin 64 => (⟨t.val,by omega⟩ : Fin 128)) (i:=q) (h:=small))

#assert_proof_axioms row
#assert_proof_axioms inject
#assert_proof_axioms identity
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Trace
