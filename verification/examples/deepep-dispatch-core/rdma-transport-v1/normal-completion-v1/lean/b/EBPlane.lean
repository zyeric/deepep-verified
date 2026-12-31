import ChainJoin

/-! Keep the existing finite writer universe. Its notification and
validation cuts are unchanged. Move the data service cut to the actual
copy instruction of this hit. This constructs an idealized fabric. -/
namespace Q1.Progress.Output.Evening.Model
open CommVerify.DeepEP.Normal
open Chain.Channel (Mem)
open CommVerify.ProxySnapshot
variable {a : Chain.Channel} (ch : D) (bytes : Nat → Chain.Row)
    (init : Nat → Nat) (h : a.Valid) (s : D) (t : a.Clock)

def view (r : Chain.Reader) (data : Bool) (i : a.T s) (b : Chain.ByteIx) : Lookup :=
  { Mem.view r data i b with
    served := if data then t.serve r s i b else (a.rx r s i).inspect }

def plane : a.Plane s (a.Mem s) :=
  { Mem.plane ch bytes init h s with view := view s t }

theorem land : (plane ch bytes init h s t).Land ch bytes := by
  have l := Mem.land ch bytes init h s
  exact ⟨l.location,l.write,l.after,l.network⟩

def Later {a : Chain.Channel} (c : a.Clock) :=
  ∀ r s (i : a.T s) b, (Chain.get a.p s i).mask.testBit r.val = true →
    (a.rx r s i).inspect ≤ c.serve r s i b

theorem look (after : Later t) : (plane ch bytes init h s t).Look t := by
  have ok := Mem.look ch bytes init h s
  refine ⟨?_,ok.offered,fun _ _ _ _ _ => rfl⟩
  intro r data i b act
  have x := ok.read r data i b act
  have le : (a.rx r s i).inspect ≤ (view s t r data i b).served := by
    cases data with
    | false => exact Nat.le_refl _
    | true => exact after r s i b act
  exact ⟨x.reader,x.location,x.serial,Nat.le_trans (Nat.le_of_lt (h.window s r i).2.1) le,
    ⟨x.valid.1,le,le,fun _ => Nat.le_refl _⟩,.inl rfl⟩

#assert_proof_axioms land
#assert_proof_axioms look
end Q1.Progress.Output.Evening.Model
