import O1Streams

/-! The additional order hypothesis is on all routing decisions, skips
included. Project the selected list from that order using the input flags.
No equality of output positions, keys or values is an input. -/
namespace Q1.Progress.Output.Bridge
open CommVerify.DeepEP.Normal
open N9.ForwarderBatch (Event Inputs Step State)
variable {B : Launch} {v : Pair.Trace B} {d c : D} {s : S} {a : Safe.Plan}
  {r : R} {q n : Nat}

def vote : Option Event → Option Chain.Pos
  | some (.skip s q) | some (.copyToNvl s q _) => some (s,q)
  | _ => none

def votes {b : Input} (u : Run b) (d : D) (r : R) (n : Nat) :=
  (List.range n).filterMap fun i => vote (u.event d r i)

def pos (m : Mark) : Chain.Pos := (m.source,m.ticket)

theorem InputMatch.takes (h : InputMatch B d a) (c r s q) :
    Chain.takes (a.chan c).p r (s,q) = ((B.slice c).cfg d r).routed s q := by
  rw [Chain.takes,Inputs.routed,Input.logical]
  simp only [Chain.get,h.streams,packets,Inputs.mask,Input.cfg,Input.records,List.getElem?_map]
  cases ((B.slice c).tokens d s)[q]? <;> rfl

theorem skipRoute {b : Input} {u : Run b}
    (eq : u.event d r n = some (.skip s q)) : (b.cfg d r).routed s q = false := by
  have h {x y : State} (step : Step (b.cfg d r) x (.skip s q) y) :
      (b.cfg d r).routed s q = false := by
    cases step with
    | skip _ off => exact off
  exact h (u.emitted eq)

theorem selectedOne (h : InputMatch B d a) (u : Run (B.slice c)) (r i) :
    (stamp i (u.event d r i)).toList.map pos =
    (vote (u.event d r i)).toList.filter (Chain.takes (a.chan c).p r) := by
  cases eq : u.event d r i with
  | none => rfl
  | some e =>
    cases e <;> try rfl
    · simp only [vote,stamp,Option.toList,List.map_nil,List.filter_cons,h.takes,skipRoute eq]
      rfl
    · simp only [vote,stamp,Option.toList,List.map_cons,List.map_nil,List.filter_cons,h.takes,
        (copyStep eq).1]
      rfl

theorem selected (h : InputMatch B d a) (u : Run (B.slice c)) (r n) :
    (log u d r n).map pos = (votes u d r n).filter (Chain.takes (a.chan c).p r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have add : votes u d r (n+1) = votes u d r n ++ (vote (u.event d r n)).toList := by
      rw [votes,votes,List.range_succ,List.filterMap_append]
      simp only [List.filterMap_cons,List.filterMap_nil]
      cases vote (u.event d r n) <;> rfl
    rw [append,List.map_append,ih,add,List.filter_append,selectedOne h]

theorem closedLedger {b : Input} {u : Run b} (cold : u.state 0 = World.initial b)
    (ready : Complete b (u.cut n)) (d r) : ledger u d r n = log u d r n := by
  have full : taken u d r n = b.rows d r := (ready.windows d r).2.1
  rw [ledger,List.take_of_length_le]
  rw [logSize cold,full]
  exact Forward.tail_bound ((u.sound n).endp d r).reached

def Follows (v : Pair.Trace B) (d : D) (a : Safe.Plan) (r : R) (n : Nat) :=
  ∀ c, Chain.examined ((a.chan c).path r).log = votes (v.channel c) d r n

theorem filtered (cold : v.state 0 = Pair.initial B) (done : Done v n)
    (h : InputMatch B d a) (order : Follows v d a r n) (c : D) :
    Chain.hits (a.chan c).p r ((a.chan c).path r).log = (ledger (v.channel c) d r n).map pos := by
  rw [closedLedger (congrFun cold c) (done c),selected h,Chain.hits,order]

#assert_proof_axioms selected
#assert_proof_axioms filtered
end Q1.Progress.Output.Bridge
