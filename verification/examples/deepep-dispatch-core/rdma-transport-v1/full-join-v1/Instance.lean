import Close

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin
open CommVerify.EventGraph Prehead

abbrev Ranges := List (List Bool)
abbrev Reports := List (Nat × List Operand)

-- Only lane zero supplies a route bit. Other ignored inputs are false.
def expand (b : Ranges) : Offers := b.map fun batch =>
  batch.map fun hit (i : Lane) => i.val == 0 && hit

def peerRanges (rows : List Ranges) (r : Peer) : Offers :=
  expand (rows[r.val]?.getD [])

def entries (ss : Reports) : List Entry := ss.map fun s => (0,s.1,s.1)

def operands (ss : Reports) (x : Entry) : Prehead.Scan :=
  fun r => ((ss.lookup x.2.1).getD [])[r.val]?.getD none

-- Only count and head are consumed. No claim about physical timestamps.
def columnsOf (heads : List Nat) : Group :=
  ⟨heads.length, fun _ => heads.map fun k => ⟨k,0,0,0,0,0⟩⟩

def Fits (heads : List Nat) (ss : Reports) (rows : List Ranges) :=
  Bounded (entries ss) ∧
  Minimum heads.length (entries ss) (operands ss) ∧
  Reached heads.length (entries ss) (operands ss) (peerRanges rows) ∧
  Admitted (columnsOf heads) (entries ss) ∧
  ∀ r, (traces (peerRanges rows r) 0).flatten.length = heads.length

instance (heads : List Nat) (ss : Reports) (rows : List Ranges) :
    Decidable (Fits heads ss rows) := by unfold Fits; infer_instance

def Claim (heads : List Nat) (ss : Reports) (rows : List Ranges) :=
  ∀ {E A : Type} {p : Program E A Nat} {e : Execution E Nat},
    ∀ (f : Forward (columnsOf heads) p e)
      (t : Return (columnsOf heads) (entries ss) p e),
    Shared p e f t (operands ss) → f.offers = peerRanges rows →
    Consistent p e → Protected t f

theorem prove {heads : List Nat} {ss : Reports} {rows : List Ranges}
    (ok : Fits heads ss rows) : Claim heads ss rows := by
  intro E A p e f t s linked h
  exact close f t s h ok.1 (by rw [linked]; exact ok.2.2.1) ok.2.1 ok.2.2.2.1

#assert_proof_axioms prove
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin
