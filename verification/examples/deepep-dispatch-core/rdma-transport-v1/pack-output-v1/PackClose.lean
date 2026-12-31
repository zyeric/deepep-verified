import PackOut

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

open Prehead
variable {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
  {L : Ledger e offers pc} {r : Peer}

namespace Pack
variable {x : Origins p L false} {f : Frame x r} {h : Flow f}

namespace Ordinary
variable (o : Ordinary h) (a : Sender x)

theorem unpack (j : Nat) (hj : j < (L.jobs r).length) (k : Fin 4) (w : Bool) :
    operand e o.load j k w = a.row r j ((if w then 1548 else 1544)+k.val) % 4294967296 :=
  (congrArg decode (funext fun b => (generic a hj (o.access j hj k w b)).value)).trans
    (topWord _ _ _ _)

def expected (j : Nat) (k : Fin 4) :=
  localize (beginAt o.dst r o.count) o.count (a.row r j (1544+k.val))

def pair (j : Nat) (k : Fin 4) : Prop :=
  e.readValue (o.out.read (f.row j) (key k false)) = o.expected a j k ∧
  e.readValue (o.out.read (f.row j) (key k true)) =
    filterWeight (o.expected a j k) (a.row r j (1548+k.val))

theorem transformed (api : e.cause h.snap.finish h.snap.start) (j : Nat)
    (hj : j < (L.jobs r).length) (k : Fin 4) : o.pair a j k := by
  have valid : Legal false (a.row r j) := a.legal _ _ (Sender.range x r j hj)
  obtain ⟨id,bits⟩ := valid.2.2 rfl k k.isLt
  have idx : result e o.load (beginAt o.dst r o.count) o.count j k = o.expected a j k := by
    unfold result
    rw [o.unpack a j hj k false]
    exact congrArg (localize _ _) (cast _ id)
  have weight : operand e o.load j k true = a.row r j (1548+k.val) :=
    (o.unpack a j hj k true).trans (Nat.mod_eq_of_lt bits)
  obtain ⟨i,w⟩ := o.transform j hj k
  rw [idx,weight] at w
  exact ⟨(o.out.exact api j hj _).2.trans (i.trans idx),(o.out.exact api j hj _).2.trans w⟩

-- Cover the actual last read regardless of which service or lane
-- completes last. No head advance based solely on X completion.
inductive Use (o : Ordinary h) (j : Nat) : E → Prop where
  | xByte (b) : Use o j (h.service b j)
  | rank (l b) : Use o j (f.load l j b)
  | maskByte (l b) : Use o j (o.masks.read l j b)
  | field (k w b) : Use o j (o.load j k w b)

structure Complete : Prop where
  core : Basic a h o.masks
  scalar : ∀ j, j < (L.jobs r).length → ∀ b, Exact p e (o.out.read (f.row j) b) (o.out.write j b)
  metadata : ∀ j, j < (L.jobs r).length →
    decode (fun b => e.readValue (o.out.read (f.row j) (rankKey b))) = (which L r j).1.val ∧
    decode (fun b => e.readValue (o.out.read (f.row j) (maskKey b))) = mask (a.row r j)
  topk : ∀ j, j < (L.jobs r).length → ∀ k, o.pair a j k
  late : ∀ j, j < (L.jobs r).length → ∀ k w b,
    Read a f j (top k b w) (o.load j k w b) ∧ e.cause (h.post j) (o.load j k w b)
  retired : ∀ j, j < (L.jobs r).length → ∀ u, o.Use j u → Safe f j u

theorem close (api : e.cause h.snap.finish h.snap.start) : o.Complete a := by
  have base := basic a o.masks api
  refine ⟨base,o.out.exact api,?_,o.transformed a api,?_,?_⟩
  · intro j hj
    constructor
    · refine Eq.trans (congrArg decode (funext fun b => ?_)) (a.headerValue r j hj)
      exact (o.out.exact api j hj _).2.trans ((o.metadata j hj b).2.2.1.trans
        ((base.rank j hj 0 b).value.trans (a.origin r j hj _).symm))
    · have bound : mask (a.row r j) < 256 := (flags (a.legal _ _ (Sender.range x r j hj))).1
      refine Eq.trans (congrArg decode (funext fun b => ?_)) (word (mask (a.row r j)) (by omega))
      refine (o.out.exact api j hj _).2.trans ((o.metadata j hj b).2.2.2.trans
        ((base.bitmap j hj 0 b).value.trans ?_))
      rw [show (flagByte false b).val = 1540+b.val from rfl,wire,
        ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
        Nat.add_sub_cancel_left]
  · intro j hj k w b
    exact ⟨generic a hj (o.access j hj k w b),(o.afterPost j hj k w b).ordered f.ok⟩
  · intro j hj u used
    cases used with
    | xByte b => exact (base.payload j hj b).2
    | rank l b => exact (base.rank j hj l b).safe
    | maskByte l b => exact (base.bitmap j hj l b).safe
    | field k w b => exact (generic a hj (o.access j hj k w b)).safe

#assert_proof_axioms close
#assert_proof_axioms transformed
end Ordinary
end Pack
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
