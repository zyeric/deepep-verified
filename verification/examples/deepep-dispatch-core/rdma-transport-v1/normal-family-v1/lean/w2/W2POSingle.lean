import W2POWitness
import DSingle
import DSeparated

/-! A common nonempty customer. Keep the n, A provider, original C,
all four B runs and supplied q chosen once by Wrap.single. Only the
cross-component order varies between the two pre-schedule witnesses. -/
namespace Q1.Progress.Output.Dispatch.W2PO
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

section General
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}

def Comparison {g : Graph} {z : DeviceView v n u g}
    (p : Boundary g) (o : Observers z) (a : Source v n u) :=
  let maps := Collate.maps g a.g a.m
  let w := carried g a
  Preserves o p (reverseGap g) a.g ∧
  Need (Collate.view a.g z) maps (fun i j => ¬ (Collate.graph g a.g).x.cause i j) ∧
  Positive (p.observing a.g o) maps w ∧
  (∀ gear, ¬ Shared (p.observing a.g o) maps gear (p.woven a.g).p) ∧
  Negative ((reverseGap g).observing a.g o) maps w

theorem compare {g : Graph} {z : DeviceView v n u g}
    (p : Boundary g) (o : Observers z) (a : Source v n u)
    (cut : Cut v n) (sep : ∀ d, Live.Unique z d)
    (pre : Overlay.Before (p.inserted a.g z) (Collate.maps g a.g a.m))
    {d} (x : Direct.Row v d n) : Comparison p o a := by
  have pos := inserted o p a cut sep pre
  exact ⟨preserves o p (reverseGap g) a.g,separated z a.g a.m,pos,
    one_unlinked (g := p.woven a.g) (z := p.inserted a.g z)
      (p.observing a.g o) (m := Collate.maps g a.g a.m)
      x (.tile 7) (.x 7) rfl (pos.absent d x (.tile 7) (.x 7) rfl),
    counter o a cut sep x⟩

variable (b : Consumer.Both v n u) (run : Original.Programs b) (size : Consumer.Rings b)
    (norm : Original.Standard b run) (clk : Original.Calls b run) (cut : Cut v n)
    (a : Source v n u)

theorem atCompletion {d} (x : Direct.Row v d n) :
    Comparison (Ordered.gap b run size norm clk cut)
      (Original.readers b run size norm clk cut) a := by
  have sep := fun k => Live.unique (Original.withReaders b run size norm clk cut) k cut
    (Live.extend _ k cut (Live.separated k size
      (Original.normalized b run norm) (Original.anchored b run clk)))
  exact compare _ _ a cut sep (Ordered.before b run size norm clk cut a) x
end General

open Wrap

def Test {n : Nat} (ready : Q1.Progress.Evening.Provider v n)
    (finish : v.Finished n) (a : Source v n input) :=
  let b := channels input ready finish fits
  let size := rings input ready finish fits
  let cut := atCut ready.cold finish
  Separate.Apart b size cut a ∧
  Comparison (Ordered.gap b (run b) size (standard b) (calls b) cut)
    (Original.readers b (run b) size (standard b) (calls b) cut) a

theorem single :
    ∃ n, ∃ cut : Cut v n, Fixed v n ∧
      (∀ k, Viability.PairTest .history v (fun _ _ => true) k) ∧
      ∃ h : Q1.Progress.Evening.Provider v n, ∃ a : Source v n input,
        Witness h cut.done a ∧ Test h cut.done a ∧ ∃ q : Supplied input fits h cut.done,
          Entrance.SameGraph input fits h cut.done a q ∧ Confirmed q ∧ q.Indexed ∧ q.Public := by
  obtain ⟨n,cut,fixed,hist,h,a,proof,q,same,conf,indexed,publicData⟩ := Wrap.single
  obtain ⟨e,t,col⟩ := witness cut 1 0 1
  let b := channels input h cut.done fits
  let size := rings input h cut.done fits
  let x : Direct.Row v 0 n := ⟨7,e,col.actual⟩
  exact ⟨n,cut,fixed,hist,h,a,proof,
    ⟨Separate.exhibit b size cut a h,
      atCompletion b (run b) size (standard b) (calls b) cut a x⟩,
    q,same,conf,indexed,publicData⟩

#assert_proof_axioms compare
#assert_proof_axioms atCompletion
#assert_proof_axioms single
#print axioms atCompletion
#print axioms single
end Q1.Progress.Output.Dispatch.W2PO
