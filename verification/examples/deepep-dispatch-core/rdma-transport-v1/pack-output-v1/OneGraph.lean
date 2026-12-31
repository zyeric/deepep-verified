import PackWord

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.One
open CommVerify.EventGraph Prehead

-- One deterministic, strictly ordered projection, solely for witnessing
-- satisfiability. Each projected location has a single writer. Timestamps
-- are logical cuts, never hardware timings or a proposed device axiom.
inductive Addr where
  | input (b : Nat)
  | scalar (row key : Nat)
  | processed
  | stage (b : Nat)
  | rd (b : Nat)
  | forward (b : Nat)
  | nvl (b : Nat)
  | receiver (b : Nat)
  | dst (row b : Nat)
  | rt (s : Fin 2)
  | credit (s : Fin 2)
  | report (s : Fin 2) (r : Peer) (head : Bool)
  | nt
  | nh
  | ignored

def time : Addr → Nat
  | .input _ => 0
  | .scalar .. => 5850
  | .stage _ => 20
  | .processed => 50
  | .rd _ => 100
  | .rt _ => 200
  | .forward _ => 3300
  | .nvl _ => 4300
  | .nt => 4700
  | .receiver _ => 5400
  | .dst .. => 5900
  | .nh => 6300
  | .report s _ head => if head then 6001 else 4000+4000*s.val
  | _ => 0

-- Destination domain 0, rank 0, two experts per rank. One local ID,
-- one off-domain ID and two padding IDs, all with nonzero weights.
def input (b : Nat) :=
  if b < 1536 then b % 256 else if b = 1536 then 1
  else if b < 1544 then 0 else if b = 1544 then 1 else if b = 1545 then 19
  else if b < 1548 then Pack.invalid else 1065353216 + (b-1548)

def byteValue (b : Nat) := Pack.wire 1 input b

def value : Addr → Nat
  | .input b => input b
  | .scalar _ k => if k < 8 then byteValue (1536+k)
    else if k = 8 then 1 else if k < 12 then Pack.invalid
    else if k = 12 then 1065353216 else 0
  | .stage b | .rd b | .forward b | .nvl b | .receiver b | .dst _ b => byteValue b
  | .rt s => s.val
  | .report s _ true => s.val
  | .report _ _ false | .nt | .nh | .processed => 1
  | _ => 0

inductive E where
  | w (a : Addr)
  | rd (a : Addr) (t lane : Nat)
  | ctl (t lane : Nat)

def stamp : E → Nat
  | .w a => time a
  | .rd _ t _ | .ctl t _ => t

def addr : E → Addr
  | .w a | .rd a .. => a
  | .ctl .. => .ignored

-- Event parameters outside the projection are not extra reads. Only
-- reader 0 hits. All eight inspect the same routing bitmap.
def projected : Addr → Nat → Nat → Bool
  | .nvl b, t, l => decide (
      (b < 1536 ∧ t = 5300 ∧ l = 0) ∨
      (1536 ≤ b ∧ b < 1544 ∧ t = 5000 ∧ l < 32) ∨
      (1544 ≤ b ∧ b < 1576 ∧ t = 5750 ∧ l = (b-1544)%16/4))
  | .input b, t, l => decide (b < 1552 ∧ t = 10 ∧ l = 0)
  | .processed, t, l => decide (t = 60 ∧ l = 0)
  | .stage b, t, l => decide (b < 1576 ∧ t = 80 ∧ l = b%32)
  | .rt s, t, l => decide (s = 1 ∧ t = 300 ∧ l < 8)
  | .rd b, t, l => decide ((b = 1540 ∧ t = 3000 ∧ l < 8) ∨
      (b < 1584 ∧ t = 3200 ∧ l = 0))
  | .forward b, t, l => decide (b < 1576 ∧ t = 4200 ∧ l = 0)
  | .nt, t, l => decide (t = 4800 ∧ l = 0)
  | .receiver b, t, l => decide (b < 1536 ∧ t = 5800 ∧ l = 0)
  | .dst row b, t, l => decide (row = 0 ∧ b < 1536 ∧ t = 8500 ∧ l = 0)
  | .scalar row k, t, l => decide (row = 0 ∧ k < 16 ∧ t = 8500 ∧ l = 0)
  | _, _, _ => false

def access : E → Access
  | .w _ => .write
  | .rd a t l => if time a < t ∧ projected a t l then .read else .other
  | .ctl .. => .other

def p : Program E Addr Nat where
  access := access
  address := addr
  writeValue u := value (addr u)
  programOrder u v := stamp u < stamp v
  -- Only the control words synchronize. Payload RF carries no implicit
  -- release/acquire edge and the final head refund stays relaxed.
  release
    | .w (.rt _) | .w .nt | .w .processed | .w (.report ..) => True
    | _ => False
  acquire
    | .rd (.rt _) .. | .rd .nt .. | .rd .processed .. | .rd (.report ..) .. => True
    | _ => False
  scopeCompatible _ _ := True
  initializes _ := False

def e : Execution E Nat where
  readsFrom u := .w (addr u)
  readValue u := value (addr u)
  coherence _ _ := False
  cause u v := stamp u < stamp v

theorem writer {u : E} {a : Addr} (wr : p.access u = .write) (atCell : p.address u = a) :
    u = .w a := by
  subst a
  cases u with
  | w => rfl
  | rd => simp [p, access] at wr; split at wr <;> contradiction
  | ctl => contradiction

theorem prior {u : E} (rd : p.access u = .read) : e.cause (e.readsFrom u) u := by
  cases u with
  | rd a t _ => change time a < t; simp [p,access] at rd; exact rd.1
  | _ => contradiction

theorem same {u v : E} (a : p.access u = .write) (b : p.access v = .write)
    (eq : p.address u = p.address v) : u = v :=
  (writer a eq).trans (writer b rfl).symm

theorem ok : Consistent p e where
  rfIsWrite _ := rfl
  rfSameAddress _ := rfl
  valueAgreement _ := rfl
  programOrderCausal h := h
  directSyncCausal h _ _ _ := prior h
  causeTrans := Nat.lt_trans
  causeIrrefl _ := Nat.lt_irrefl _
  coherenceTyped h := False.elim h
  coherenceTrans h := False.elim h
  coherenceIrrefl _ h := h
  coherenceTotal a b h ne := False.elim (ne (same a b h))
  causalWritesCoherent a b h cause := by cases same a b h; exact Nat.lt_irrefl _ cause
  initializationCoherent _ _ _ h := False.elim h
  noCommunicationCycle ab comm := by
    cases comm with
    | readsFrom rd => exact Nat.lt_asymm ab (prior rd)
    | fromRead _ co => exact co

theorem cross (u v : E) (t : Nat) (lo : stamp u < t) (hi : t+1 < stamp v) : Crossing p e u v :=
  ⟨.ctl t 0,.ctl (t+1) 1,lo,.inr (Nat.lt_succ_self _),hi⟩

#assert_proof_axioms ok
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.One
