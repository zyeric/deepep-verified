import ParamSource
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal
open CommVerify.EventGraph

namespace Q

structure Plan {q : Q} (h : q.Valid) where
  grant : q.Wrap → q.End
  room : ∀ k : q.Wrap, (grant k).val ≤ k.val.val ∧ k.val.val < (grant k).val+q.capacity

def Valid.standard {q : Q} (h : q.Valid) : Plan h := ⟨h.grant,h.room⟩

namespace Plan
variable {q : Q} {h : q.Valid} (t : Plan h)

def source (t : Plan h) : Ev q → Ev q
  | .see a => .post (h.select a)
  | .poll k => .pay (t.grant k)
  | .load j u => .put j u.field
  | .pull j w => .fill j w
  | .fetch j f => .emit j f
  | e => e

-- A serialization for existence only. A see immediately follows one of
-- the possibly many posts with that value. A poll can reuse an earlier grant.
def clock (t : Plan h) : Ev q → Nat × Nat
  | .prior _ => (0,0)
  | .post k => (q.top k,2*k.val+1)
  | .see a => (a.val,2*(h.select a).val+2)
  | .load j _ => (q.batch j,2*q.tails.length+5*j.val+3)
  | .fill j _ => (q.batch j,2*q.tails.length+5*j.val+4)
  | .pull j _ => (q.batch j,2*q.tails.length+5*j.val+5)
  | .emit j _ => (q.batch j,2*q.tails.length+5*j.val+6)
  | .pay a => (a.val,2*q.tails.length+5*q.n+7)
  | .poll k => ((t.grant k).val,2*q.tails.length+5*q.n+8)
  | .put j _ => (j.val,2*q.tails.length+5*q.n+9)
  | .fetch _ _ => (q.n+1,1)

def lt (t : Plan h) (a b : Ev q) := (t.clock a).1 < (t.clock b).1 ∨
  (t.clock a).1 = (t.clock b).1 ∧ (t.clock a).2 < (t.clock b).2

include t
theorem trans {a b c} : t.lt a b → t.lt b c → t.lt a c := by unfold lt;omega
theorem irrefl (a) : ¬t.lt a a := by unfold lt;omega
theorem lower (a : Cell) (b : Ev q) (hb : ∀ c, b ≠ .prior c) : t.lt (.prior a) b := by
  cases b with
  | prior c => exact False.elim (hb c rfl)
  | _ => simp [lt,clock] <;> omega

theorem advance {a b} (hp : po a b) : t.lt a b := by
  cases a <;> cases b <;> simp [po] at hp
  case post.post i j =>
    have l : q.top i ≤ q.top j := List.pairwise_iff_getElem.mp h.ordered _ _ i.isLt j.isLt hp
    simp only [lt,clock];omega
  case pay.pay => exact .inl hp

theorem separate {a b} (wa : access a = .write) (wb : access b = .write)
    (ad : addr a = addr b) (ne : a ≠ b) : t.lt a b ∨ t.lt b a := by
  suffices t.clock a ≠ t.clock b by
    unfold lt
    rw [Ne,Prod.ext_iff] at this
    omega
  intro eq
  cases a <;> cases b <;> simp [access,addr,clock] at wa wb ad eq
  case fill.fill i w j z =>
    have ij : i.val = j.val := by omega
    exact ne (by rw [Fin.ext ij,ad])
  all_goals first
    | exact ne (by rw [ad])
    | exact ne (by rw [Subtype.ext eq])
    | exact ne (by rw [Fin.ext eq,ad.2])
    | exact ne (by rw [h.route.disjoint _ _ ad.1,ad.2])
    | exact ne (by congr 1 <;> first | exact Fin.ext (by omega) | assumption)
    | omega

theorem retireLt (i j : q.I) (w : XWord) (l : i.val < j.val) :
    t.lt (.pull i w) (.fill j w) := by
  have := h.nondecreasing (Nat.le_of_lt l)
  simp only [lt,clock];omega

theorem basic {r} (hr : access r = .read) :
    access (t.source r) = .write ∧ addr (t.source r) = addr r ∧ t.lt (t.source r) r := by
  cases r <;> simp [access] at hr
  case see a => simp [access,addr,source,lt,clock,h.chosen]
  case poll k => simp [access,addr,source,lt,clock]
  case load j _ => exact ⟨rfl,rfl,.inl (h.partition j).1⟩
  case pull => simp [access,addr,source,lt,clock]
  case fetch j _ => exact ⟨rfl,rfl,.inl (Nat.lt_succ_of_le (h.partition j).2.1)⟩

theorem latest {r b} (hr : access r = .read) (wb : access b = .write)
    (ad : addr (t.source r) = addr b) (l : t.lt (t.source r) b) : t.lt r b := by
  cases r <;> cases b <;> simp [access,addr,source] at hr wb ad
  all_goals simp only [lt,source,clock,h.chosen] at l ⊢
  all_goals try omega
  case load.put i u j f =>
    have dist := distance h.positive (a:=i.val) (b:=j.val) (by omega) ad.1
    have := (h.partition i).2.2.1
    omega
  case fetch.emit i f j g =>
    have eq := h.route.disjoint _ _ ad.1
    subst j
    omega
end Plan
end Q
end CommVerify.DeepEP.Normal
