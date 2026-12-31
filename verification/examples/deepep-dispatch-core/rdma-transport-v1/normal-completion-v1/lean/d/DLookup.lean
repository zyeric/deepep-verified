import DPath

/-! A reader can ask by the original source and token. There is no
default read for a missing token. A successful answer uses an actual
host event, with the three reverse lookups and original row witness
available from the same proof. -/
namespace Q1.Progress.Output.Dispatch.Lookup
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2700000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g} {o : Observers z}
    {m : ∀ d, Direct.Map v d n g.E g.A} {fill pull : CellsAt v n g}
    {d : D} {r : R} {s : S} {t : Nat}

def answer (o : Observers z) (d : D) (r : R) (s : S) (t : Nat) (f : F) :=
  (Inverse.query B d r s t).map (fun k => g.x.readValue (o.host d r k f))

theorem miss (o : Observers z) (d : D) (r : R) (s : S) (t : Nat) (f : F) :
    answer o d r s t f = none ↔ ¬ wants B d r s t := by
  rw [← Inverse.query_none]
  unfold answer
  cases Inverse.query B d r s t <;> simp

theorem byToken (h : EndToEnd z o m fill pull) (yes : wants B d r s t) :
    ∃ e, ∃ a : Actual v d r n e, e.key B = (s,t) ∧
      Inverse.query B d r s t = some (e.row B d r) ∧
      (∀ other, Actual v d r n other → other.key B = (s,t) → other = e) ∧
      let x : Direct.Row v d n := ⟨r,e,a⟩
      ∃ j w k, Through z o (m d) x j w k (fill d x) (pull d x) ∧
        ∀ f, answer o d r s t f = some (Q.spec ((u.bytes d).input r) s t f) := by
  obtain ⟨_,joined⟩ := h.final.together
  obtain ⟨e,a,key,_,only⟩ := (joined.result.keys d r s t).mp yes
  have query : Inverse.query B d r (e.key B).1 (e.key B).2 = some (e.row B d r) :=
    Inverse.query_iff.mpr a.source
  rw [key] at query
  obtain ⟨j,w,k,found⟩ := h.each d ⟨r,e,a⟩
  refine ⟨e,a,key,query,only,j,w,k,found,?_⟩
  intro f
  have value := (found.row.read f).value
  change g.x.readValue (o.host d r (e.row B d r) f) =
    Q.spec ((u.bytes d).input r) (e.key B).1 (e.key B).2 f at value
  rw [key] at value
  unfold answer
  rw [query]
  exact congrArg some value

theorem answer_iff (h : EndToEnd z o m fill pull) (d : D) (r : R) (s : S) (t : Nat) (f : F) (b : Nat) :
    answer o d r s t f = some b ↔ wants B d r s t ∧ b = Q.spec ((u.bytes d).input r) s t f := by
  by_cases yes : wants B d r s t
  · obtain ⟨_,_,_,_,_,_,_,_,_,fields⟩ := byToken h yes
    rw [fields]
    exact ⟨fun eq => ⟨yes,(Option.some.inj eq).symm⟩,fun x => congrArg some x.2.symm⟩
  · rw [(miss o d r s t f).mpr yes]
    exact ⟨fun eq => by contradiction,fun x => (yes x.1).elim⟩

#assert_proof_axioms miss
#assert_proof_axioms byToken
#assert_proof_axioms answer_iff
#print axioms byToken
#print axioms answer_iff
end Q1.Progress.Output.Dispatch.Lookup
