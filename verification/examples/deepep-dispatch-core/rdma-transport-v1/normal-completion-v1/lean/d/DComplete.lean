import DPrivate
import DFlow

/-! For given domain programs, use their original Joints and the fixed
field provider directly. This intermediate lemma does not generate a
reference implementation for either component. The two graph orders and
the actual clock bindings survive in the strengthened execution. -/
namespace Q1.Progress.Output.Dispatch.Entrance
open CommVerify.DeepEP.Normal CommVerify.EventGraph Ordered
set_option maxRecDepth 32768
set_option maxHeartbeats 3800000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (b : Consumer.Both v n u) (run : Original.Programs b)
    (rings : Consumer.Rings b) (usual : Original.Standard b run)
    (clk : Original.Calls b run) (cut : Cut v n) (a : Source v n u)

structure Realized : Prop where
  source : a.Traceable
  joint : Connected b run rings usual clk cut a.g a.m a.write a.read
  queries : let g := shell b run rings usual clk cut
            let z := view b run rings usual clk cut a.g
            let o := host b run rings usual clk cut a.g
            Lookup.Answers z o (Live.all o (Collate.maps g a.g a.m))
              (stage g a.g a.write) (stage g a.g a.read)
  path : let g := shell b run rings usual clk cut
         let z := view b run rings usual clk cut a.g
         let o := host b run rings usual clk cut a.g
         XFlow z o (Live.all o (Collate.maps g a.g a.m))
           (stage g a.g a.write) (stage g a.g a.read)

theorem complete (ready : Q1.Progress.Evening.Provider v n)
    (link : Ordered.Private a.g a.write a.read) :
    Realized b run rings usual clk cut a := by
  have h := connect b run rings usual clk cut a.g a.m a.write a.read ready a.bindings a.stored
  exact ⟨a.traced,h,Lookup.answers h.fields.shared,h.flow link⟩

#assert_proof_axioms complete
#print axioms complete
end Q1.Progress.Output.Dispatch.Entrance
