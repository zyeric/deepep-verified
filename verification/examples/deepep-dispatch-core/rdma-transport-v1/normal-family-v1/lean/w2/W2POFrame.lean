import W2PODevice

/-! A row-indexed alternative retaining the additional Ordered.Bracket
client. Those two cause families are deliberately absent from local PO.
Only RowLink is used to specify their endpoints, never output values. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Frame
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 3700000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} (b : Boundary g) (z : DeviceView v n u g) (a : Source v n u)

def Levels := ∀ d r, ∀ j : (z.plan d).Event r, ∀ byte k,
  b.side ((z.port d).capture.ingress j byte) = 0 ∧
  b.side ((z.port d).capture.ev j.1 r (.put j.2 k)) = 2

def BoundaryPairs (R : (Collate.graph g a.g).E → (Collate.graph g a.g).E → Prop) :=
  ∀ d, ∀ x : Direct.Row v d n, ∀ j : (z.plan d).Event x.r,
    DLayout.RowLink v n d x.r (z.plan d) x.item j →
    ∀ byte f k,
      R (Collate.device g a.g ((z.port d).capture.ingress j byte))
        (Collate.cells g a.g (a.write d x f)) ∧
      R (Collate.cells g a.g (a.read d x f))
        (Collate.device g a.g ((z.port d).capture.ev j.1 x.r (.put j.2 k)))

def pair (i j : (Collate.graph g a.g).E) :=
  ∃ d, ∃ x : Direct.Row v d n, ∃ e : (z.plan d).Event x.r,
    DLayout.RowLink v n d x.r (z.plan d) x.item e ∧
    ∃ byte f k, (i = Collate.device g a.g ((z.port d).capture.ingress e byte) ∧
      j = Collate.cells g a.g (a.write d x f)) ∨
      (i = Collate.cells g a.g (a.read d x f) ∧
        j = Collate.device g a.g ((z.port d).capture.ev e.1 x.r (.put e.2 k)))

theorem pair_iff (R : (Collate.graph g a.g).E → (Collate.graph g a.g).E → Prop) :
    (∀ i j, pair z a i j → R i j) ↔ BoundaryPairs z a R := by
  constructor
  · intro h d x j pos byte f k
    exact ⟨h _ _ ⟨d,x,j,pos,byte,f,k,.inl ⟨rfl,rfl⟩⟩,
      h _ _ ⟨d,x,j,pos,byte,f,k,.inr ⟨rfl,rfl⟩⟩⟩
  · rintro h i j ⟨d,x,e,pos,byte,f,k,left|right⟩
    · obtain ⟨rfl,rfl⟩ := left
      exact (h d x e pos byte f k).1
    · obtain ⟨rfl,rfl⟩ := right
      exact (h d x e pos byte f k).2

variable (levels : Levels b z)
    (pre : Overlay.Before (b.inserted a.g z) (Collate.maps g a.g a.m))

include levels in
theorem bound : BoundaryPairs z a (b.woven a.g).x.cause := by
  intro d x j _ byte f k
  obtain ⟨lo,hi⟩ := levels d x.r j byte k
  exact ⟨(b.edges a.g _ _ (a.write d x f) lo hi).1,
    (b.edges a.g _ _ (a.read d x f) lo hi).2⟩

def minimal : Trim (b.order a.g) where
  edge i j := (Overlay.schedule pre).extra i j ∨ pair z a i j
  bounded h := h.elim (Overlay.schedule pre).justified
    ((pair_iff z a _).mpr (bound b z a levels) _ _)

theorem rules (R : (Collate.graph g a.g).E → (Collate.graph g a.g).E → Prop) :
    (∀ i j, (minimal b z a levels pre).edge i j → R i j) ↔
      Need (b.inserted a.g z) (Collate.maps g a.g a.m) R ∧ BoundaryPairs z a R := by
  constructor
  · intro h
    exact ⟨(Thin.edge_iff (b.order a.g) pre R).mp (fun _ _ e => h _ _ (.inl e)),
      (pair_iff z a R).mp (fun _ _ e => h _ _ (.inr e))⟩
  · rintro ⟨fields,span⟩ i j (f|k)
    · exact (Thin.edge_iff (b.order a.g) pre R).mpr fields i j f
    · exact (pair_iff z a R).mpr span i j k

theorem covers :
    let r := minimal b z a levels pre
    Need (b.inserted a.g z) (Collate.maps g a.g a.m) r.x.cause ∧
    BoundaryPairs z a r.x.cause :=
  (rules b z a levels pre _).mp (fun _ _ e => Hull.add e)

theorem bracket :
    let r := minimal b z a levels pre
    Ordered.Bracket (z.move (Device.embed b r))
      (Ordered.stage g a.g a.write) (Ordered.stage g a.g a.read) := by
  dsimp only
  intro d x j t h byte f k
  exact (covers b z a levels pre).2 d x j h.positions byte f k

theorem onSchedule (s : Schedule (minimal b z a levels pre).graph) :
    let r := minimal b z a levels pre
    Ordered.Bracket ((z.move (Device.embed b r)).move s.inclusion)
      (Ordered.stage g a.g a.write) (Ordered.stage g a.g a.read) := by
  dsimp only
  intro d x j t h byte f k
  exact (covers b z a levels pre).2 d x j h.positions byte f k

theorem levels_at (plans : Consumer.Both v n u) (run : Original.Programs plans)
    (size : Consumer.Rings plans) (norm : Original.Standard plans run)
    (clk : Original.Calls plans run) (cut : Cut v n) :
    Levels (Ordered.gap plans run size norm clk cut)
      (Original.withReaders plans run size norm clk cut) :=
  fun _ _ _ _ _ => ⟨rfl,rfl⟩

#assert_proof_axioms pair_iff
#assert_proof_axioms bound
#assert_proof_axioms minimal
#assert_proof_axioms rules
#assert_proof_axioms covers
#assert_proof_axioms bracket
#assert_proof_axioms onSchedule
#assert_proof_axioms levels_at
#print axioms rules
#print axioms onSchedule
end Q1.Progress.Output.Dispatch.W2PO.Frame
