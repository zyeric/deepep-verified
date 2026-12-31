import SiteRows
set_option maxRecDepth 4096

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

-- NVL arena at each logical rank, before fixing the FIFO.
-- Keep a single current launch. Other invocations must have quiesced
-- and their final values must be represented as initialization.
namespace Image

inductive Transfer where
  | tile (owner : Fin 16) (ch : Fin 2) (peer : Fin 8) (j : Nat) (c : Col)
  | counter (owner : Fin 16) (ch : Fin 2) (peer : Fin 8) (isTail : Bool) (b : Nat)
  | prefixWord (owner : Fin 16) (byte : Fin 256)

def Transfer.loc : Transfer → A
  | .tile r ch s j c => (r.val,offset ch s (j%4) (4*c.val))
  | .counter r ch s t _ => (r.val,101632 + (if t then 64 else 0) + (8*ch.val+s.val)*4)
  | .prefixWord r b => (r.val,101376+b.val)

def Transfer.valid : Transfer → Prop
  | .tile _ _ _ j _ => j < 128
  | .counter _ _ _ _ b => b < 64
  | .prefixWord .. => True

def put (j : Nat) (c : Col) := Transfer.tile 15 0 0 j c
def post (b : Nat) := Transfer.counter 15 0 0 true b
def pay (b : Nat) := Transfer.counter 8 0 7 false b

-- Bounds here follow from the selected channel of the marked fixture.
theorem candidate {w : Transfer} (h : w.valid) {j : Nat} {c : Col} (eq : w.loc = data j c) :
    ∃ i, i < 128 ∧ i%4 = j%4 ∧ w = put i c := by
  cases w with
  | tile r ch s i b =>
    obtain ⟨o,a,d,t,l⟩ := isolate r ch s (i%4) (4*b.val) j c s.isLt (by omega) (by omega) eq
    refine ⟨i,h,t,?_⟩
    unfold put
    congr 1 <;> apply Fin.ext <;> omega
  | _ => simp [Transfer.loc,data,offset] at eq; (repeat' split at eq) <;> omega

theorem signal {w : Transfer} (h : w.valid) (eq : w.loc = tailCell) :
    ∃ i, i < 64 ∧ w = post i := by
  cases w with
  | counter r ch s t i =>
    cases t <;> simp [Transfer.loc,tailCell] at eq
    · omega
    refine ⟨i,h,?_⟩
    unfold post
    congr 1 <;> apply Fin.ext <;> omega
  | _ => simp [Transfer.loc,tailCell,offset] at eq;omega

theorem returned {w : Transfer} (h : w.valid) (eq : w.loc = head) :
    ∃ i, i < 64 ∧ w = pay i := by
  cases w with
  | counter r ch s t i =>
    cases t <;> simp [Transfer.loc,head] at eq
    · refine ⟨i,h,?_⟩
      unfold pay
      congr 1 <;> apply Fin.ext <;> omega
    · omega
  | _ => simp [Transfer.loc,head,offset] at eq;omega

variable {U B : Type} {P : Program U B Nat} {X : Execution U Nat}

structure Arena (P : Program U B Nat) where
  loc : A → B
  separate : ∀ a b, a.1 < 16 → b.1 < 16 → a.2 < 101760 → b.2 < 101760 →
    loc a = loc b → a = b
  write : Transfer → U
  -- Includes other ranks and queues. Ranges outside these arenas are
  -- permitted, including RDMA and result arrays.
  writers : ∀ w, P.access w = .write →
    P.initializes w ∨ (∀ a, a.1 < 16 → a.2 < 101760 → P.address w ≠ loc a) ∨
    ∃ t, t.valid ∧ w = write t ∧ P.address w = loc t.loc
  cleared : ∀ w, P.access w = .write → P.initializes w →
    (P.address w = loc head ∨ P.address w = loc tailCell) → P.writeValue w = 0
  issued : ∀ j, j < 128 → ∀ c, P.access (write (put j c)) = .write ∧
    ¬P.initializes (write (put j c)) ∧ P.address (write (put j c)) = loc (data j c)

theorem bounded (w : Transfer) : w.loc.1 < 16 ∧ w.loc.2 < 101760 := by
  cases w <;> simp [Transfer.loc,offset] <;> (repeat' split) <;> omega

theorem Arena.cover (a : Arena P) {w : U} (wr : P.access w = .write)
    {b : A} (hr : b.1 < 16) (hb : b.2 < 101760) (eq : P.address w = a.loc b) :
    P.initializes w ∨ ∃ t, t.valid ∧ w = a.write t ∧ t.loc = b := by
  rcases a.writers w wr with init|out|⟨t,h,rfl,atLoc⟩
  · left; exact init
  · exact False.elim (out b hr hb eq)
  · exact .inr ⟨t,h,rfl,a.separate _ _ (bounded t).1 hr (bounded t).2 hb (atLoc.symm.trans eq)⟩

def Arena.versions (a : Arena P) (c : Col) : Versions 128 4 P where
  put j := a.write (put j c)
  typed q h := ⟨(a.issued q h c).1,(a.issued q h c).2.1⟩
  cover := by
    intro q h w wr eq
    rcases a.cover wr (b:=data q c) (by change 15 < 16;decide) (bounded (put q c)).2
        (eq.trans (a.issued q h c).2.2) with init|⟨t,v,rfl,atLoc⟩
    · exact .inl init
    obtain ⟨i,lt,same,rfl⟩ := candidate v atLoc
    exact .inr ⟨i,lt,same,rfl⟩

#assert_proof_axioms Arena.versions
end Image

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
