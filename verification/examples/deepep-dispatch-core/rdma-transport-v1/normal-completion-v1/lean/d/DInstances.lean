import DJoined

/-! A consumer with the four supplied channel Joints as input. The two
Safe.Executions and their Correct certificates are outputs. The call
clock and the non-read convention are checked on those Joints. -/
namespace Q1.Progress.Output.Dispatch.Original
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (b : Consumer.Both v n u)

abbrev Channels := Reference.Parts (fun d => (b d).plan)

variable (j : Channels b)
def programs : Programs b := fun d => ⟨j d⟩

def SameClock := ∀ d c, (j d c).flow.c = (b d).clock c
def Nonread := ∀ d c r e, Q.access e ≠ .read → ((j d c).e r).readsFrom e = e

theorem safe (d : D) : Safe.Correct (programs b j d) ∧
    ∀ c, (programs b j d).run c = j d c :=
  ⟨Safe.safety _,fun _ => rfl⟩

variable (rings : Consumer.Rings b) (usual : Nonread b j) (clk : SameClock b j) (cut : Cut v n)
    (a : Graph)

theorem fromChannels (reads : Q1.Progress.Evening.Provider v n)
    (m : ∀ d, Direct.Map v d n a.E a.A)
    (cells : ∀ d, Direct.Binding v n (u.bytes d) a.p a.x (m d)) :
    let run := programs b j
    let g := DeviceView.bothGraph cut (projected b run rings usual clk)
    let full := Collate.graph g a
    let out := together b run rings usual clk cut a
    (∀ d, Safe.Correct (run d)) ∧
      Final out (observe b run rings usual clk cut a) full.p full.x (Collate.maps g a m) ∧
      (∀ d c, HEq ((out.runs d).run c) (j d c)) ∧
      (∀ r, full.x.readsFrom (Collate.cells g a r) = Collate.cells g a (a.x.readsFrom r) ∧
            full.x.readValue (Collate.cells g a r) = a.x.readValue r) :=
  ⟨fun d => (safe b j d).1,assemble b (programs b j) rings usual clk cut a reads m cells⟩

#assert_proof_axioms safe
#assert_proof_axioms fromChannels
#print axioms fromChannels
end Q1.Progress.Output.Dispatch.Original
