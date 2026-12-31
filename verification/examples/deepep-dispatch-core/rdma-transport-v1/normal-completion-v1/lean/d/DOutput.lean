import DDevice

/-! At an active scatter address the only possible writes are the
initialization and the emit of its unique queue position. Prove the
claim in the original graph, not in a graph with the competitors erased. -/
namespace Q1.Progress.Output.Dispatch.Capture
open CommVerify.EventGraph CommVerify.DeepEP.Normal
open Chain (Reader)
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {g : Graph} {p : Safe.Plan} {r : Reader} (z : Capture g p)

def out (j : p.Event r) (f : F) :=
  (z.device j.1 r).place.addr (.output (p.row j) f)

theorem emit (j : p.Event r) (f : F) :
    g.p.access (z.ev j.1 r (.emit j.2 f)) = .write ∧
    g.p.address (z.ev j.1 r (.emit j.2 f)) = z.out j f ∧
    ¬g.p.initializes (z.ev j.1 r (.emit j.2 f)) :=
  ⟨(z.device j.1 r).place.writer (w := .emit j.2 f) rfl,
    (z.device j.1 r).place.located _,fun h => ((z.device j.1 r).place.init _).mp h⟩

theorem written (j : p.Event r) (f : F) :
    g.p.writeValue (z.ev j.1 r (.emit j.2 f)) =
      Q.spec (p.input r) (p.key j).1 (p.key j).2 f := by
  obtain ⟨source,value⟩ := z.fetch j f
  have eq := g.ok.valueAgreement ((z.device j.1 r).place.reader (r := .fetch j.2 f) rfl)
  change g.x.readValue (z.ev j.1 r (.fetch j.2 f)) =
    g.p.writeValue (g.x.readsFrom (z.ev j.1 r (.fetch j.2 f))) at eq
  rw [source] at eq
  exact eq.symm.trans value

private theorem sameQueue {c : D} (i j : (p.q c r).I)
    (eq : (p.q c r).toRoute.row i = (p.q c r).toRoute.row j) : i = j := by
  have hs := p.disjoint (r := r) ⟨c,i⟩ ⟨c,j⟩ eq
  exact Fin.ext (congrArg (fun k : p.Event r => k.2.val) hs)

theorem possible (j : p.Event r) (f : F) (w : g.E) (wr : g.p.access w = .write)
    (loc : g.p.address w = z.out j f) :
    w = z.ev j.1 r (.emit j.2 f) ∨ g.p.initializes w := by
  let m := (z.device j.1 r).place
  obtain ⟨b,rfl⟩ := m.cover (.emit j.2 f) w wr loc
  have kind : Q.access b = .write := (m.typed b).symm.trans wr
  have same : Q.addr b = .output (p.row j) f := m.separate ((m.located b).symm.trans loc)
  cases b <;> simp only [Q.access,Q.addr] at kind same <;> try contradiction
  · exact .inr ((m.init _).mpr trivial)
  · rename_i i k
    obtain ⟨row,rfl⟩ := Q.Cell.output.inj same
    have eq : i = j.2 := sameQueue (p := p) (r := r) (c := j.1) i j.2 row
    subst i
    exact .inl rfl

theorem latest (j : p.Event r) (f : F) (w : g.E) (wr : g.p.access w = .write)
    (loc : g.p.address w = z.out j f) :
    w = z.ev j.1 r (.emit j.2 f) ∨ g.x.coherence w (z.ev j.1 r (.emit j.2 f)) := by
  obtain ⟨write,h,regular⟩ := z.emit j f
  exact (z.possible j f w wr loc).imp_right (fun init =>
    g.ok.initializationCoherent wr write (loc.trans h.symm) init regular)

theorem alternative (j : p.Event r) (f : F) :
    ∃ w, g.p.access w = .write ∧ g.p.address w = z.out j f ∧
      w ≠ z.ev j.1 r (.emit j.2 f) := by
  let m := (z.device j.1 r).place
  let old := Q.Ev.prior (q := p.q j.1 r) (.output (p.row j) f)
  refine ⟨m.event old,m.writer rfl,m.located old,?_⟩
  intro same
  have eq := m.inj (b := .emit j.2 f) same
  contradiction

#assert_proof_axioms emit
#assert_proof_axioms written
#assert_proof_axioms possible
#assert_proof_axioms latest
#assert_proof_axioms alternative
#print axioms latest
#print axioms written
end Q1.Progress.Output.Dispatch.Capture
