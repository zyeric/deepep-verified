import LWOutput

/-! Different admissible schedules need not agree on the merge order,
the first finish or the extent of a batch.  Original keys determine the
source ticket and the dense row, even on two unrelated supplied graphs. -/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 4200000

variable {B : Launch} {v v' : Pair.Trace B} {n n' : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
    {h' : Q1.Progress.Evening.Provider v' n'} {done' : v'.Finished n'}
    (q : Supplied u fit h done) (z : Supplied u fit h' done')

theorem allAnswers : Lookup.answer q.observers = Lookup.answer z.observers := by
  funext d r s t f
  by_cases yes : wants B d r s t
  · have v₁ := (q.checked.2.1.read d r s t f _).mpr ⟨yes,rfl⟩
    have v₂ := (z.checked.2.1.read d r s t f _).mpr ⟨yes,rfl⟩
    exact v₁.trans v₂.symm
  · exact ((q.byKey d r s t).2 f |>.mpr yes).trans (((z.byKey d r s t).2 f).mpr yes).symm

def SameInput (q : Supplied u fit h done) (z : Supplied u fit h' done') :=
  Lookup.answer q.observers = Lookup.answer z.observers ∧
  ∀ d r e, ∀ a : Actual v d r n e, ∃ y, ∃ b : Actual v' d r n' y,
    e.key B = y.key B ∧ e.row B d r = y.row B d r ∧
    e.point.channel = y.point.channel ∧ e.source = y.source ∧ e.token = y.token ∧
    e.ticket = y.ticket ∧ address e.ticket = address y.ticket ∧
    (∀ g, Actual v' d r n' g → e.row B d r = g.row B d r → g = y) ∧
    let x : Direct.Row v d n := ⟨r,e,a⟩
    let x' : Direct.Row v' d n' := ⟨r,y,b⟩
    Entry q x ∧ Entry z x' ∧ ∀ f,
      q.source.g.x.readValue (DHost.sample (q.observers.host d) x f) =
        z.source.g.x.readValue (DHost.sample (z.observers.host d) x' f)

theorem sameInput : SameInput q z := by
  refine ⟨allAnswers q z,?_⟩
  intro d r e a
  let x : Direct.Row v d n := ⟨r,e,a⟩
  have routes : Routes B B d r := fun _ _ => Iff.rfl
  obtain ⟨y,b,key,row,one,values⟩ :=
    (q.source.bindings d).rebatch (z.source.bindings d) x done'.complete routes
      (fun _ _ _ => rfl)
  have source : e.key B = y.key B := key
  have loc := Inverse.actual a
  rw [source] at loc
  have common := Option.some.inj (loc.symm.trans (Inverse.actual b))
  have num : e.ticket = y.ticket := congrArg Inverse.Indices.rdma common
  let x' : Direct.Row v' d n' := ⟨r,y,b⟩
  refine ⟨y,b,source,row,congrArg Inverse.Indices.channel common,congrArg Prod.fst source,
    congrArg Inverse.Indices.token common,num,congrArg address num,one,entry q x,entry z x',?_⟩
  obtain ⟨_,_,_,a₁,_⟩ := entry q x
  obtain ⟨_,_,_,a₂,_⟩ := entry z x'
  intro f
  exact (a₁.path.fromOutput f).trans ((values f).trans (a₂.path.fromOutput f).symm)

#assert_proof_axioms allAnswers
#assert_proof_axioms sameInput
#print axioms sameInput
end Q1.Progress.Output.Dispatch.Late
