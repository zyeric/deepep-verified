import OneFlow
import PackSender

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.One
open CommVerify.EventGraph Prehead SenderRelay

theorem legal : Pack.Legal false input := by
  refine ⟨?_,?_,?_⟩
  · intro b h
    simp [input,h]
    omega
  · intro i hi
    simp [input,show 1536+i < 1544 by omega]
    (repeat' split) <;> omega
  · intro _ k hk
    have eq : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases eq with rfl | rfl | rfl | rfl <;> simp [input,Pack.admissible]

theorem fields (b : Nat) : Pack.wire 1 input b = byteValue b := rfl

-- The one remote batch uses the same processed-tail acquire on all
-- bytes. Its producer-to-bitmap and coordinator-to-lane crossings are
-- explicitly distinct from the peer read and landing write.
def ready (q b : Nat) (h : q = 0) :
    LocalReady p e q (.w (.stage b)) (.rd .processed 60 0) where
  packed _ := .ctl 30 0
  handover := cross _ _ 25 (by change 20 < 25; decide) (by change 26 < 30; decide)
  cut := {}
  prior := .initial
  enter := .ctl 40 0
  take := by simp [Takes]
  done := by change 30 < 40; decide
  next := ⟨1,0⟩
  advance := by decide +kernel
  out := .w .processed
  held := by change 40 < 50; decide
  value := rfl
  pair := ⟨rfl,rfl,trivial,trivial,trivial⟩
  issued := by change q < 1; omega

def buffer (s : Fin 2) (b : Nat) : Return (group s) [] p e :=
  { ret s b with
    replace := fun _ => .w (.stage b)
    sampled := by
      have h : ∀ x : Fin 2, ∀ a, ∀ j : Fin ((group x).rows a).length,
          ((group x).rows a)[j].head = 0 := by decide +kernel
      intro a j nz; exact False.elim (nz (h s a j)) }

def stage (s : Fin 2) (b : Nat) (hb : b < 1576) : Pack.Stage (run s) (ret s b) where
  buf := buffer s b
  issue := rfl
  poll := rfl
  credit := rfl
  typed _ _ := ⟨rfl,fun no => no⟩
  owners q h _ wr eq := .inr ⟨q,h,rfl,writer wr eq⟩
  leg q h := {
    sample := .rd .processed 60 0
    window := ready q b (only h).2
    read := .rd (.stage b) 80 (b%32)
    distribute := cross _ _ 70 (by change 60 < 70; decide) (by change 71 < 80; decide)
    access := by simp [p,access,time,projected,hb]
    addr := rfl
    copy := by change 80 < 100; decide
    value := rfl
  }

def path (s : Fin 2) (b : Nat) (hb : b < 1576) : Pack.Path (run s) (ret s b) :=
  if s = 1 then .peer (stage s b hb) else .direct

theorem stageRead (b : Fin 1576) :
    Exact p e (.rd (.stage b.val) 80 (b.val%32)) (.w (.stage b.val)) :=
  (stage 1 b.val b.isLt).current (slot 1 b.val) 0 (by decide +kernel)

def sender : Pack.Sender origins where
  token _ q := q
  init _ _ k := .w (.input k)
  load _ _ k := .rd (.input k) 10 0
  source _ _ _ k hk :=
    ⟨by simp [p,access,time,projected, show k < 1552 from hk],rfl,rfl,by change 0 < 10; decide, fun _ wr eq => .inl (writer wr eq)⟩
  legal _ _ _ := legal
  path s b := path s b.val b.isLt
  before := by
    intro s q lt b k _
    obtain ⟨rfl,rfl⟩ := only lt
    change 10 < 20
    decide
  pack := by
    intro s q lt b
    obtain ⟨rfl,rfl⟩ := only lt
    exact (fields b.val).symm
  bitmap _ _ _ := rfl

#assert_proof_axioms sender
#assert_proof_axioms legal
#assert_proof_axioms fields
#assert_proof_axioms stageRead
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.One
