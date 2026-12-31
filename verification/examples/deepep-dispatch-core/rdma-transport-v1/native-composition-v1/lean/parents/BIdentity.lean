import BUnique

namespace Q1.Progress.Native.Joint
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S}
variable {q i j k n m p l h t v z b e f : Nat}
variable {B : Launch} {c : D}

/-- Local token t is packed by t%7. The record stores the global token
identifier. Generation and slot are calculated from the filtered ticket. -/
structure Token (B : Launch) (c d : D) (s : S) (t q : Nat) : Prop where
  hit : t ∈ (B.slice c).tokens d s
  ticket : (B.slice c).ticket d s t = q
  index : (B.slice c).first s + t < B.length s
  side : ((B.slice c).first s + t < B.cut s ↔ c = 0)
  mask : B.mask s d ((B.slice c).first s + t) ≠ 0
  image : ∀ r, (((B.slice c).cfg d r).records s)[q]? =
    some ⟨s,(B.slice c).first s + t,(B.mask s d ((B.slice c).first s + t)).val⟩
  route : ∀ r, ((B.slice c).cfg d r).routed s q =
    (B.mask s d ((B.slice c).first s + t)).val.testBit r.val

theorem token (hit : t ∈ (B.slice c).tokens d s)
    (id : (B.slice c).ticket d s t = q) : Token B c d s t q := by
  obtain ⟨inRange,nonzero⟩ := ((B.slice c).mem _ _ _).mp hit
  have sides : (B.slice c).first s + t < B.length s ∧
      ((B.slice c).first s + t < B.cut s ↔ c = 0) := by
    rcases two c with h|h
    · subst c
      have bounds := (B.partition s t).1.mp inRange
      simpa [Launch.slice] using bounds
    · subst c
      let idx := (B.slice 1).first s + t
      have bounds := (B.partition s idx).2.mp ⟨Nat.le_add_right _ _,by simpa [idx] using inRange⟩
      exact ⟨bounds.1,iff_of_false (Nat.not_lt_of_ge bounds.2) (by decide)⟩
  subst q
  refine ⟨hit,rfl,sides.1,sides.2,fun zero => nonzero (congrArg Fin.val zero),?_,
    fun r => (B.slice c).routed r hit⟩
  intro r
  have bound := (B.slice c).ticket_lt hit
  unfold Input.total at bound
  simp only [Input.cfg,Input.records,List.getElem?_map,List.getElem?_eq_getElem bound,Option.map_some]
  exact congrArg (fun i => some (N9.ForwarderBatch.RecordImage.mk s ((B.slice c).first s + i)
    ((B.slice c).flags s d i))) ((B.slice c).lookup hit)

theorem Token.separate {c' d' : D} {t' q' : Nat}
    (x : Token B c d s t q) (y : Token B c' d' s t' q') (ne : c ≠ c') :
    (B.slice c).first s + t ≠ (B.slice c').first s + t' := by
  intro same
  have side := x.side
  rw [same,y.side] at side
  rcases two c with a|a <;> rcases two c' with b|b <;> simp_all

theorem Token.same {t' q' : Nat} (x : Token B c d s t q) (y : Token B c d s t' q')
    (slot : q % 4 = q' % 4) (age : q / 4 = q' / 4) : q = q' ∧ t = t' := by
  have eq : q = q' := by omega
  exact ⟨eq,ticketUnique x.hit y.hit (x.ticket.trans (eq.trans y.ticket.symm))⟩

theorem Ballot.reconcile (out : Ballot u d s r q m j p l b e z k)
    (inspect : CreditBridge.Inspect u d s r q i)
    (finish : CreditBridge.Access u d s r q f (.fullWait s q) ∨
      CreditBridge.Access u d s r q f (.skip s q)) :
    i = b ∧ f = e := by
  constructor
  · exact Occurrence.unique ⟨_,inspect.1,.inspect _ _⟩ (atInspect out.path.inspect)
  · rcases finish with wait|skip
    · exact Occurrence.unique ⟨_,wait.1,.wait⟩ (atClose out.path.route)
    · exact Occurrence.unique ⟨_,skip.1,.skip⟩ (atClose out.path.route)

theorem Ballot.record {w : Run (B.slice c)} (out : Ballot w d s r q m j p l b e z k)
    (original : Token B c d s t q) :
    w.event d r b = some (.inspect s q (q%4) (B.mask s d ((B.slice c).first s+t)).val) ∧
    ((B.mask s d ((B.slice c).first s+t)).val.testBit r.val = false → Skips w d r s e q) ∧
    ((B.mask s d ((B.slice c).first s+t)).val.testBit r.val = true →
      ∃ i, b < i ∧ i < e ∧ Copies w d r s i q ∧ Waits w d r s e q) :=
  routeOf out.path original.hit original.ticket

#assert_proof_axioms token
#assert_proof_axioms Token.separate
#assert_proof_axioms Token.same
#assert_proof_axioms Ballot.reconcile
#assert_proof_axioms Ballot.record
end Q1.Progress.Native.Joint
