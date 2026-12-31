import AMUnified
import AMTick
import AMNecessary

/-! A consumer of the new interfaces. The witness is built once and
used even for executions reversing a serial comparison. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Seven
open CommVerify.EventGraph (Consistent Execution)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Ended emit fetch)
open EveningC.SerialCut (program execution)
open Entrance
open Independent (good fits B)
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000

local notation "bytes0" => Independent.payload.bytes
local notation "shared0" => Independent.payload

def Queries (m : Nat) {p : Posting good} (X : Execution (Event p) Nat) :=
  ∀ k, m ≤ k → Cell X k = specification shared0 ∧
    (∃ j, Cell X k 0 1 0 1 j (.x 7) 16) ∧
    (∃ j, Cell X k 0 1 0 6 j (.x 7) 26) ∧
    (∀ f j a, ¬ Cell X k 1 1 0 6 j f a) ∧
    (∀ j, ¬ Cell X k 0 1 0 6 j (.x 7) 16)

theorem queries {m : Nat} {h : Provider good m} {done : good.Finished m}
    {z : Entrance.Supplied shared0 fits h done} (main : Endpoint z)
    {p : Posting good} {X : Execution (Event p) Nat}
    (a : Cell X = Visible z) : Queries m X := by
  intro k le
  have ok := (_root_.W2.Stream.allCuts bytes0 h.cold p).2.1 k
  have first := ((complete h.cold done p).2 _ (tablesOf shared0 h.cold
    (p := p) (X := execution (_root_.W2.Stream.trace bytes0 h.cold p)) rfl).outputs k le)
  have eq : Cell X k = Cell (_root_.W2.Stream.history bytes0 h.cold p k) k :=
    (congrFun a k).trans (main.data.all k p _ ok).symm
  rw [eq]
  refine ⟨first.1,first.2.1,first.2.2,?_,?_⟩
  · intro f j b cell
    exact Independent.shape.2.2.2.2.2.2.2 (sound ok cell).1
  intro j cell
  have wrong := (sound ok cell).2.2.2
  have right := (DLayout.seedWord B 0 1 0 6 7).trans (show DLayout.tag 0 6 7 = 26 by decide +kernel)
  exact (by decide : 26 ≠ 16) (right.symm.trans wrong)

theorem client :
    ∃ m, ∃ h : Provider good m, ∃ first : First good m,
      let z := W2.Rise.model shared0 fits h first.1
      AllAt z ∧ Online.packed good m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∃ e : Ended good, e.last < m ∧ e.issue.d = 0 ∧ e.issue.r = 1 ∧
        e.issue.item.key B = (0,6) ∧
        ∀ p : Posting good,
          let s := _root_.W2.Stream.trace bytes0 h.cold p
          let rel := guarded shared0 h.cold p
          let Y := least s rel
          let Z := recause (execution s) (insert rel (fetch p e (.x 7)) (emit p e (.x 6)))
          Freedom shared0 h.cold p e (.x 6) (.x 7) ∧
          Linked z rel Y ∧ Linked z rel Z ∧ Queries m Y ∧ Queries m Z ∧
          (∀ X, Consistent (ordered (program s) rel) X →
            Linked z rel X ∧ FamilyAt shared0 h.cold rel X ∧ Queries m X) ∧
          ∀ R X, Consistent (ordered (program s) R) X → Queries m X := by
  obtain ⟨m,h,first,main,accept,_,answer,_,all⟩ := Examples.seven
  let z := W2.Rise.model shared0 fits h first.1
  have cert := allAt z main
  let q := Posting.now good
  have init := (_root_.W2.Stream.allCuts bytes0 h.cold q).2.1 m
  obtain ⟨_,⟨_,e,lt,d,r,key,_⟩,_⟩ := all m (Nat.le_refl m) q _ init
  refine ⟨m,h,first,cert,accept,answer,e,lt,d,r,key,?_⟩
  intro p s rel Y Z
  have free := freedom shared0 h.cold p e (.x 6) (.x 7) (by decide)
  obtain ⟨_,_,_,_,_,_,_,_,_,y0,z0,_⟩ := free
  have left := (cert.certified p Y y0.1.valid).1
  have right := (cert.certified p Z z0.1.valid).1
  refine ⟨freedom shared0 h.cold p e (.x 6) (.x 7) (by decide),left,right,
    queries main left.cells,queries main right.cells,?_,?_⟩
  · intro X ok
    obtain ⟨linked0,fam⟩ := cert.certified p X ok
    exact ⟨linked0,fam,queries main linked0.cells⟩
  intro R X ok
  exact queries main (cert.any p R X ok).1

#assert_proof_axioms queries
#assert_proof_axioms client
#print axioms client
end Q1.Progress.Output.Dispatch.Late.Night.AM.Seven
