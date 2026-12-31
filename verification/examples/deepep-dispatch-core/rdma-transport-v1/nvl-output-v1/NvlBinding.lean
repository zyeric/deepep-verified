import NvlOutput
import NvlSamples
import NvlGuard

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

open Prehead
variable {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
  {L : Ledger e offers pc} {r : Peer} {cached : Bool}

open Check
variable {x : Origins p L cached} {f : Frame x r}
  {ep : Fin 2} {a b : Tokens} {base : Fin 2 → Nat} {js : Jobs} {us : List Record}

def low (i : Fin 4) : Fin 1536 := ⟨i.val, by omega⟩

def outgoing (h : Flow f) (j : Nat) :=
  decode (fun i => e.readValue (h.snap.read (f.row j) (low i)))

def incoming (x : Origins p L cached) (r : Peer) (j : Nat) :=
  decode (fun i => p.writeValue (x.original r (byte cached (low i)) j))

theorem preserve (h : Flow f) (delivery : h.Delivered) (j : Nat) (hj : j < (L.jobs r).length) :
    outgoing h j = incoming x r j := by
  unfold outgoing incoming
  exact congrArg decode (funext (fun i => (delivery.bytes j hj (low i)).value))

-- The finite marker claim and the abstract delivery claim meet here.
-- No probe result is used to supply a hardware visibility or RF edge.
def BoundRun (ep : Fin 2) (a b : Tokens) (base : Fin 2 → Nat) (js : Jobs) (us : List Record) :=
  ∀ {E A : Type} {p : Program E A Nat} {e : Execution E Nat}
    {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
    {L : Ledger e offers pc} {r : Peer} {x : Origins p L (ep == 1)}
    {f : Frame x r} (h : Flow f),
    e.cause h.snap.finish h.snap.start → L.jobs r = js → f.base = base →
    (∀ i (hi : i < js.length), incoming x r i = mark ep (tok a b) js[i]) →
    h.Delivered ∧ ∀ i (hi : i < js.length), ∃ u, us[i]? = some u ∧
      u.row = f.row i ∧ u.first = outgoing h i ∧ u.second = outgoing h i ∧
      u.results = List.replicate 4 (outgoing h i) ∧
      (4 ≤ i → outgoing h i ≠ mark ep (tok a b) js[i-4]) ∧
      (4 ≤ js[i].2 → outgoing h i ≠ mark ep (tok a b) (js[i].1,js[i].2-4))

theorem bind (input : Admissions (tok a b) (size a b))
    (evidence : valid ep a b base js us) : BoundRun ep a b base js us := by
  intro E A p e offers pc L r x f h api jobs start packed
  have proof := h.close api
  refine ⟨proof,?_⟩
  intro i hi
  have hj : i < (L.jobs r).length := by rwa [jobs]
  have link := (preserve h proof i hj).trans (packed i hi)
  have address := f.placed i hj
  rw [jobs,start] at address
  have unique : js.Nodup := jobs ▸ L.unique r
  obtain ⟨inRange,_,pos,_,_,_,_,_,_,rd,nv,outputs⟩ := each evidence i hi
  refine ⟨_,List.getElem?_eq_getElem (evidence.2.1 ▸ hi),pos.trans address.symm,
    rd.trans link.symm,nv.trans link.symm,?_,?_,?_⟩
  · rw [link,outputs]; rfl
  · intro wrap
    rw [link,← nv]
    exact rejects input evidence unique i hi wrap
  · intro wrap
    rw [link]
    exact Ne.symm (rdma_previous input inRange wrap)

#assert_proof_axioms preserve
#assert_proof_axioms bind
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
