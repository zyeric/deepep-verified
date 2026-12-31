import DInstances
import DFused

/-! The joint consumer. All input witnesses are universally quantified.
A is needed only at the given cut. B contributes four unmodified
channel executions. C's original writes and reads are retained, including
the original private stage. The live output uses B and the host. -/
namespace Q1.Progress.Output.Dispatch.Original
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3100000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (b : Consumer.Both v n u) (run : Programs b) (rings : Consumer.Rings b)
    (usual : Standard b run) (clk : Calls b run) (cut : Cut v n)
    (a : Graph) (m : ∀ d, Direct.Map v d n a.E a.A)
    (fill pull : CellsAt v n a)

noncomputable abbrev device := DeviceView.bothGraph cut (projected b run rings usual clk)
noncomputable abbrev complete := Collate.graph (device b run rings usual clk cut) a

def stage (g : Graph) (a : Graph) (s : CellsAt v n a) : CellsAt v n (Collate.graph g a) :=
  fun d x f => Collate.cells g a (s d x f)

structure Verified : Prop where
  safe : ∀ d, Safe.Correct (run d)
  clocks : Calls b run
  exact : ∀ d c, HEq (((together b run rings usual clk cut a).runs d).run c) ((run d).run c)
  reads : let g := device b run rings usual clk cut
          let h := Collate.graph g a
          ∀ r, h.x.readsFrom (Collate.cells g a r) = Collate.cells g a (a.x.readsFrom r) ∧
            h.x.readValue (Collate.cells g a r) = a.x.readValue r
  fields : let g := device b run rings usual clk cut
           Live.Fused (together b run rings usual clk cut a) (observe b run rings usual clk cut a)
             (Collate.maps g a m) (stage g a fill) (stage g a pull)

theorem verify (reads : Q1.Progress.Evening.Provider v n)
    (cells : ∀ d, Direct.Binding v n (u.bytes d) a.p a.x (m d))
    (stored : ∀ d, ∀ x : Direct.Row v d n, ∀ f,
        a.x.readsFrom (pull d x f) = fill d x f ∧ a.x.readValue (pull d x f) = (u.bytes d).wire x f) :
    Verified b run rings usual clk cut a m fill pull := by
  obtain ⟨endp,same,keep⟩ := assemble b run rings usual clk cut a reads m cells
  refine ⟨fun d => Safe.safety (run d),clk,same,keep,
    Live.fused endp (Live.computed b run rings usual clk cut a) ?_ ?_⟩
  · exact fun d => Live.outside (withReaders b run rings usual clk cut) d a (m d)
  · intro d x f
    obtain ⟨rf,val⟩ := keep (pull d x f)
    exact ⟨rf.trans (congrArg (Collate.cells (device b run rings usual clk cut) a)
        (stored d x f).1),val.trans (stored d x f).2⟩

#assert_proof_axioms verify
#print axioms verify
end Q1.Progress.Output.Dispatch.Original
