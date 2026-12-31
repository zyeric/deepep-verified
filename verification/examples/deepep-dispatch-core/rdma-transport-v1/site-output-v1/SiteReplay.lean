import SiteInstance
set_option maxRecDepth 4096

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Example
open Image

def inverse (c l : Nat) : Use :=
  if h : c < 384 then .x ⟨c,h⟩
  else if c < 386 then .header ⟨l%32,by omega⟩ ⟨c%2,by omega⟩
  else if c < 390 then .idx ⟨(c-386)%4,by omega⟩
  else .wt ⟨(c-390)%4,by omega⟩

theorem recover (u : Use) : inverse u.col u.lane = u := by
  cases u <;> simp only [Use.col,Use.lane] <;> unfold inverse <;>
    (repeat' split) <;> first | omega | (congr 1 <;> apply Fin.ext <;> simp only <;> omega) | (simp [Fin.ext_iff];omega) | rfl

variable (x : Body)

def ticket : E → Nat
  | .read j _ => j
  | _ => 0

def inventory : Inventory (receiver x) where
  ticket := ticket
  effect _ _ _ j c l := .read j (inverse c l)
  project j _ u := by rw [recover];exact ⟨rfl,rfl⟩
  classify := by
    intro w rd z _ bound hit
    change addr w = z at hit
    subst z
    rcases reads rd with ⟨j,v,h,rfl⟩|⟨b,_,rfl⟩|⟨b,_,_,rfl⟩
    · refine ⟨15,0,0,v.col,v.lane,h,(footprint _ _).mpr ⟨v,rfl,rfl⟩,rfl,?_⟩
      rw [recover];rfl
    · simp [addr,tailCell] at bound
    · simp [addr,head] at bound

def timed : Inventory.Clock (receiver x) where
  stamp := stamp
  mono h := h
  pair _ _ _ := rfl

def pc : PC.Binding PC.observed (receiver x) where
  ptx
    | .read _ v => PC.observed.ptx v
    | .ack k => if k = 63 then PC.observed.finalHead else PC.observed.credit
    | _ => 0
  sm
    | .read _ v => PC.observed.sm v
    | .put .. => PC.observed.putPC
    | _ => 0
  lane
    | .read _ v => v.lane
    | _ => 0
  get _ _ _ := ⟨rfl,rfl,rfl⟩
  putAt _ _ _ := rfl
  ack _ _ := rfl

-- For every measured position there really is a maximal effect in
-- this consistent projection. Its instruction need not be unique.
theorem replay (j : Nat) (h : j < 128) :
    ∃ w, (inventory x).real j w ∧
      (∀ u, (inventory x).real j u → stamp u ≤ stamp w) ∧
      (pc x).sm ((run x).readsFrom w) = PC.observed.putPC ∧
      (run x).cause w (.ack (j/2)) ∧
      (∀ cut, cut = PC.observed.wait ∨ cut = PC.observed.join →
        ¬CommVerify.Reachable (PC.avoid PC.observed cut) ((pc x).ptx w) ((pc x).ptx (.ack (j/2)))) ∧
      ∀ i, j < i → j%4 = i%4 → i < 128 → ∀ c, (run x).cause w (.put i c) := by
  obtain ⟨l,real,latest,ack,protect⟩ := (inventory x).latest (consistent x) (timed x) j h
  obtain ⟨_,_,_,put,_,cuts,_⟩ := PC.mapped PC.checked (consistent x) (inventory x) (pc x) j h _ real
  exact ⟨_,real,latest,put,ack,cuts,protect⟩

#assert_proof_axioms replay
end Example
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
