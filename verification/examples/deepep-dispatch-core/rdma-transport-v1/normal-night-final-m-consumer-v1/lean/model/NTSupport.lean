import NTOpenTrace

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader)
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open EveningC.Reuse (Access)
set_option maxRecDepth 65536
set_option maxHeartbeats 320000

variable {B : Launch} {v t : Pair.Trace B} {n m k : Nat}
  {d c s : D} {r : Reader} {j i : Nat} {q : Posting t} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "mdl" => W2.Rise.model u fit h done
local notation "orig" => channels u h done fit
local notation "op" => IngressLabel.event u fit h done
local notation "sumE" => Carrier mdl q ⊕ Pulse.Node
local notation "dates" => WireBridge.slice mdl q
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "prog" J:arg => WireBridge.code mdl q J

/-- Model-internal write footprint. Initializers have their own
    lifetime. Ordinary writes are precisely the 1584 positions of
    tickets with a real copy, even on an unfinished input. -/
def Written (v : Pair.Trace B) (k : Nat) (q : Posting t)
    (a : Carrier mdl q ⊕ Pulse.Node) :=
  ∃ d c s, ∃ i : ((Consumer.plan orig d).chan c).T s, ∃ b : ByteIx,
    a = .inl (.inl (op d c s (.put i b))) ∧ ∃ r : Reader, Occurred v k d c s r i.val .copy

def Initialized (v : Pair.Trace B) (k : Nat) (q : Posting t)
    (a : Carrier mdl q ⊕ Pulse.Node) :=
  v.Finished k ∧ ∃ d c s offset, a = .inl (.inl (op d c s (.old offset)))

def Footprint (v : Pair.Trace B) (k : Nat) (q : Posting t)
    (H : Checks q → (mdl).source.g.E) :=
  let G := WireBridge.code mdl q H
  let P := maskP G (WireBridge.slice mdl q k)
  ∀ a, mixedQuiet u fit h done q a →
    ((P.access a = .write ∧ ¬ G.initializes a) ↔ Written u fit h done v k q a) ∧
    ((P.access a = .write ∧ G.initializes a) ↔ Initialized u fit h done v k q a)

theorem footprint {H : Checks q → (mdl).source.g.E}
    (inv : Inventory u fit h done v k q H)
    (same : Viability.PairedSame v t n) (cold : v.state 0 = Pair.initial B) (le : k ≤ n) :
    Footprint u fit h done v k q H := by
  intro a quiet
  constructor
  · constructor
    · rintro ⟨write,regular⟩
      obtain ⟨d,c,s,m0,rfl⟩ := quietSite u fit h done (p:=q) a quiet
      have kind : (mdl).source.g.p.access (op d c s m0) = .write := (_root_.W2.Mask.wr.mp write).2
      cases m0 with
      | old a => exact (regular ((IngressLabel.initializes u fit h done d c s (.old a)).mpr True.intro)).elim
      | take r data i b => exact (CommVerify.DeepEP.Normal.Chain.Channel.Mem.nw r data i b
          ((IngressLabel.kind u fit h done d c s (.take r data i b)).symm.trans kind)).elim
      | put i b => exact ⟨d,c,s,i,b,rfl,(storeIff u fit h done inv same cold le d c s i b).mp write⟩
    rintro ⟨d,c,s,i,b,rfl,why⟩
    refine ⟨(storeIff u fit h done inv same cold le d c s i b).mpr why,?_⟩
    intro init
    obtain ⟨_,clash⟩ := (IngressLabel.initializesIffOld u fit h done d c s (.put i b)).mp init
    cases clash
  constructor
  · rintro ⟨write,initial⟩
    obtain ⟨d,c,s,m0,rfl⟩ := quietSite u fit h done (p:=q) a quiet
    obtain ⟨addr,rfl⟩ := (IngressLabel.initializesIffOld u fit h done d c s m0).mp initial
    exact ⟨(inv.initial d c s addr).mp write,d,c,s,addr,rfl⟩
  rintro ⟨done0,d,c,s,addr,rfl⟩
  exact ⟨(inv.initial d c s addr).mpr done0,
    (IngressLabel.initializes u fit h done d c s (.old addr)).mpr True.intro⟩

/-- Address-level exclusion includes every event in the mixed graph.
    The test ranges over modeled ingress addresses only. -/
theorem frame {H : Checks q → (mdl).source.g.E} {Y : Execution (Carrier mdl q) Nat}
    (fixed0 : OnGraph mdl) (g : Join.Recorded mdl q H Y)
    (support : Footprint u fit h done v k q H) (a : sumE) (quiet : mixedQuiet u fit h done q a)
    (outside : ∀ e, Written u fit h done v k q e → (prog H).address a ≠ (prog H).address e) :
    ∀ e, (prog H).address e = (prog H).address a →
      (maskP (prog H) (dates k)).access e = .write → (prog H).initializes e := by
  intro e addr write
  have old := ((mixedData u fit h done fixed0 g).closed e a addr).mpr quiet
  exact Classical.byContradiction fun regular => outside e ((support e old).1.mp ⟨write,regular⟩) addr.symm

#assert_proof_axioms footprint
#assert_proof_axioms frame
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
