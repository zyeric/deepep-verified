import MNPoll
import MNCall

/-! The global polling witness is supplied before completion. Keep
its RF in the control projection of each actual per-posting reference.
No authentication of an arbitrary comparison is inferred here. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (AtRead Birth Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 7200000
variable {B : Launch} {v : Pair.Trace B} {m n i j : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {c : D} {w : Word} {l : L}

variable {X : Execution Pulse.Node Nat} {f : Poll.Cursor}

def Connected (X : Execution Pulse.Node Nat) (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) :=
  ∀ c i w l, AtRead (v.channel c) i w l →
    ∃ j, X.readsFrom (.get c w i l) = .put c w j ∧
      X.readValue (.get c w i l) = (v.channel c).values i w l ∧
      NativeBirth v i c w l j ∧
      (∀ k t, Hit z p H Y k i c w l t ↔ i < k ∧ t = j) ∧
      ∀ k, Propagation.ReceiptAt v (i+1) c w l i k (Poll.part v X (i+1)) → k ≤ j

theorem connect (s : Poll.Stream v X) (original : OriginalReads z p H Y) :
    Connected X z p H Y := by
  intro c i w l ask
  obtain ⟨j,birth,rf,_⟩ := s.version (c := c) ask
  obtain ⟨q,_,_,_,one,atCut⟩ := original c i w l ask
  have prov := (nativeBirth_iff h.cold).mpr birth
  have only := one j prov
  subst q
  refine ⟨j,rf,s.samples c w i l ask,prov,atCut,?_⟩
  intro k ack
  obtain ⟨t,le,_,read,_,_⟩ := ack.source
  change X.readsFrom (.get c w i l) = .put c w t at read
  have equal := Pulse.Node.put.inj (read.symm.trans rf)
  exact Nat.le_trans le (Nat.le_of_eq equal.2.2)

theorem fromPolling (cold : v.state 0 = Pair.initial B) (services : Transit.Scheduled v)
    (s : Poll.Stream v X) (g : Poll.Frontier v X f)
    (votes : ∀ n, Ballot.Covered v n) : Inputs v :=
  ⟨services,propagationOfFrontier cold s g,priorOfStream cold s,votes⟩

theorem polling_iff (cold : v.state 0 = Pair.initial B) :
    Inputs v ↔ Transit.Scheduled v ∧ (∃ X f, Poll.Stream v X ∧ Poll.Frontier v X f) ∧
      ∀ n, Ballot.Covered v n := by
  constructor
  · intro q
    refine ⟨q.service,(Poll.service_iff v).mpr ⟨?_,visibleOfNoStale q.propagation.settled.noStale⟩,q.scans⟩
    exact fun n => ((provide_iff cold).mp ⟨q.writes n,q.scans n⟩).words
  rintro ⟨services,⟨_,_,s,g⟩,votes⟩
  exact fromPolling cold services s g votes

variable (input : DLayout.SharedInput B) (size : ∀ d, Output.Evening.Fits B d)

def WithPolling (X : Execution Pulse.Node Nat) (v : Pair.Trace B) (m : Nat) :=
  ∃ call : Established input size v m,
    let h := call.history.1.progress.readings m
    let first := call.history.1.progress.first
    let z := W2.Rise.model input size h first.1
    ∀ a : Posting v, ∃ H Y, Definite.Observations input size h first.1 a H Y ∧
      OriginalReads z a H Y ∧ Connected X z a H Y ∧
      ∀ J Z, BasisGraph z a J Z → H = J ∧ Y = Z

theorem withPolling (s : Poll.Stream v X) (call : Established input size v m) :
    WithPolling input size X v m := by
  refine ⟨call,?_⟩
  intro h first z a
  obtain ⟨f0,Y,obs,raw,one⟩ := call.original a
  exact ⟨f0,Y,obs,raw,connect s raw,one⟩

theorem endToEndPolling (cold : v.state 0 = Pair.initial B)
    (services : Transit.Scheduled v) (s : Poll.Stream v X) (g : Poll.Frontier v X f)
    (scans : ∀ n, Ballot.Covered v n) :
    ∃ m, WithPolling input size X v m ∧ ∀ j, WithPolling input size X v j → j = m := by
  obtain ⟨t,call,one⟩ := (actual_iff input size cold).mp (fromPolling cold services s g scans)
  exact ⟨t,withPolling input size s call,fun j ⟨hit,_⟩ => one j hit⟩

theorem pollingCriterion (cold : v.state 0 = Pair.initial B) (s : Poll.Stream v X) :
    (Transit.Scheduled v ∧ (∃ f, Poll.Frontier v X f) ∧ ∀ n, Ballot.Covered v n) ↔
      ∃ m, WithPolling input size X v m := by
  constructor
  · rintro ⟨services,⟨_,g⟩,votes⟩
    obtain ⟨t,hit,_⟩ := endToEndPolling input size cold services s g votes
    exact ⟨t,hit⟩
  rintro ⟨t,call,_⟩
  have q := inputsOfProgress call.history.1.progress
  exact ⟨q.service,(Poll.frontier_iff v X).mpr
    ((Poll.arrivals_iff s).mpr (visibleOfNoStale q.propagation.settled.noStale)),q.scans⟩

#assert_proof_axioms connect
#assert_proof_axioms fromPolling
#assert_proof_axioms polling_iff
#assert_proof_axioms withPolling
#assert_proof_axioms endToEndPolling
#assert_proof_axioms pollingCriterion
#print axioms endToEndPolling
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
