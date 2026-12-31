import ECReuseAccess
import ECReuse

/-!
Bind every mask/selected copy/wait event of every older colliding
generation to the receipt authorizing an actual later pack, including
a pack with no consumed output. A covering payment need not be the
exact value sampled. A single scalar crossing is not an RF witness.
-/
namespace EveningC.Reuse
open Q1.Progress Q1.Progress.Output
open Q1.Progress.Native.Joint (Token Prior Ballot Permitted Chosen)
open ForwardCredit (Use Need)

variable {B : Launch} {v : Pair.Trace B} {c d : D} {r : R} {s : S}
  {q t n i issue applyAt read request amount start lock mark p l : Nat} {op : Use}

/-- Every retained input mask names at least one payload reader,
regardless of whether a corresponding receiver has consumed its row. -/
theorem nonemptyMask {m : Fin 256} (nonzero : m ≠ 0) :
    ∃ r : R, m.val.testBit r.val = true := by
  apply Classical.byContradiction
  intro none
  apply nonzero
  apply Fin.ext
  change m.val = 0
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inRange : j < 8
  · have off : m.val.testBit j = false :=
      Bool.eq_false_iff.mpr fun bit => none ⟨⟨j,inRange⟩,bit⟩
    simp [off]
  · have hi : 256 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt inRange)
    simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le m.isLt hi)]

/-- A witness for one actual payload read, useful for ordering older
*writers*. Protecting every read still needs the universal statement. -/
theorem oldPayload (old : Prior B c (v.channel c) d s q issue amount t start lock mark p l) :
    ∃ r b i e z k, Ballot (v.channel c) d s r q amount issue p l b e z k ∧
      Copy (v.channel c) d r s q (issued (v.channel c) d r i) i ∧
      Native.Waits (v.channel c) d r s e q ∧
      l < b ∧ b < i ∧ i < e ∧ e < z ∧ z < k ∧ k < issue := by
  obtain ⟨r,on⟩ := nonemptyMask old.identity.mask
  obtain ⟨b,e,z,k,row⟩ := old.rows r
  obtain ⟨i,bi,ie,cpy,wait⟩ := (row.record old.identity).2.2 on
  exact ⟨r,b,i,e,z,k,row,⟨cpy.slot.1,rfl⟩,wait,row.path.clocks.2.1,
    bi,ie,row.path.clocks.2.2.2.1,row.decision⟩

/-- The last request can precede the last endpoint. If a request
wins on a hit, its own matching wait is strictly later. -/
theorem twoMaxima (old : Prior B c (v.channel c) d s q issue amount t start lock mark p l) :
    ∃ r op i r' op' j, Latest (v.channel c) d s q false r op i ∧
      Latest (v.channel c) d s q true r' op' j ∧
      Chosen v c i ∧ Chosen v c j ∧ l < i ∧ i ≤ j ∧ j < issue ∧
      (op = .copy → i < j) ∧
      op = (if (B.mask s d ((B.slice c).first s+t)).val.testBit r.val then .copy else .metadata) ∧
      op' = (if (B.mask s d ((B.slice c).first s+t)).val.testBit r'.val then .wait else .metadata) := by
  obtain ⟨r,op,i,a,first,lo,_⟩ := latestAccess old false
  obtain ⟨r',op',j,b,last,_,hi⟩ := latestAccess old true
  obtain ⟨_,e,_,_,row⟩ := old.rows r
  obtain ⟨_,_,_,_,other⟩ := old.rows r'
  refine ⟨r,op,i,r',op',j,a,b,first,last,lo,b.maximum r op i (.inl rfl) a.actual,hi,?_,?_,?_⟩
  · rintro rfl
    have hit : ((B.slice c).cfg d r).routed s q = true := a.actual.demand row.path c
    obtain ⟨_,_,_,_,wait⟩ := (row.record old.identity).2.2 ((old.identity.route r).symm.trans hit)
    exact Nat.lt_of_lt_of_le ((a.actual.beforeReport row.path).2.2.2.2.2 (by decide))
      (b.maximum r .wait e (.inl rfl) (.wait wait.2.2))
  · simpa [old.identity.route r] using a.kind row.path
  · simpa [old.identity.route r'] using b.kind other.path

theorem wrap (cold : v.state 0 = Pair.initial B)
    (pack : CreditBridge.Pack (v.channel c) s t n)
    (hit : t ∈ (B.slice c).tokens d s)
    (old : q < (B.slice c).ticket d s t) (slot : q%4 = (B.slice c).ticket d s t%4) :
    ∃ issue applyAt read request amount,
      Permitted B c (v.channel c) d s t n issue applyAt read request amount :=
  ((Native.Joint.safeAt v cold (n+1)).channels c).pack n (Nat.lt_succ_self _) d s t pack hit
    (by have := (Native.old_slot old slot).1; omega)

theorem everyAccess (pay : Permitted B c (v.channel c) d s t n issue applyAt read request amount)
    (old : q < (B.slice c).ticket d s t) (slot : q%4 = (B.slice c).ticket d s t%4)
    (act : Access (v.channel c) d s r q op i) :
    ∃ previous start lock mark send land b e z k,
      Prior B c (v.channel c) d s q issue amount previous start lock mark send land ∧
      Ballot (v.channel c) d s r q amount issue send land b e z k ∧
      Need (CreditBridge.spec (B.slice c) c d s) r q op ∧
      Native.Occurs (v.channel c) d r s i q op ∧ Chosen v c i ∧
      CreditBridge.present ((v.channel c).state i) d s q ∧
      land < i ∧ b ≤ i ∧ i ≤ e ∧ (op ≠ .wait → i < e) ∧
      e < z ∧ z < k ∧ k < issue ∧ issue < applyAt ∧ applyAt < read ∧ read ≤ n ∧
      q < Native.cache (v.channel c) d s t (n+1) ∧
      Native.cache (v.channel c) d s t (n+1) ≤ amount ∧
      q/4 < (B.slice c).ticket d s t/4 := by
  obtain ⟨t',a,h,m,send,land,_,prior⟩ := pay.earlier q old slot
  obtain ⟨b,e,z,k,row⟩ := prior.rows r
  obtain ⟨lo,bi,ie,iz,ev,strict⟩ := act.beforeReport row.path
  have bill := pay.bill.actual
  exact ⟨t',a,h,m,send,land,b,e,z,k,prior,row,act.demand row.path c,ev,act.chosen,
    row.resident i bi (Nat.le_of_lt iz),lo,bi,ie,strict,row.path.clocks.2.2.2.1,
    row.decision.1,row.decision.2,bill.cover.before,bill.clocks.1,bill.clocks.2,
    (pay.bill.rows q old slot).2.1,bill.cover.upper,(Native.old_slot old slot).2⟩

variable {x : Item} {clock : Clocks} {cut : Nat}

/-- The consumed older row and a later, possibly unconsumed pack.
The report, vote, payment, application and sampled request are named
before any external event correspondence is introduced. -/
theorem linePack (a : Line v d r cut x clock) (cold : v.state 0 = Pair.initial B)
    (pack : CreditBridge.Pack (v.channel x.point.channel) x.source t n)
    (hit : t ∈ (B.slice x.point.channel).tokens d x.source)
    (old : x.ticket < (B.slice x.point.channel).ticket d x.source t)
    (slot : x.ticket%4 = (B.slice x.point.channel).ticket d x.source t%4) :
    ∃ issue applyAt read request amount report vote,
      Permitted B x.point.channel (v.channel x.point.channel) d x.source t n
        issue applyAt read request amount ∧
      Ballot (v.channel x.point.channel) d x.source r x.ticket amount issue
        clock.send clock.land clock.inspect clock.wait report vote ∧
      clock.wait < report ∧ report < vote ∧ vote < issue ∧ issue < applyAt ∧
        applyAt < read ∧ read ≤ n := by
  obtain ⟨j,g,h,w,m,pay⟩ := wrap cold pack hit old slot
  obtain ⟨p,l,b,e,z,k,row⟩ := (pay.bill.rows x.ticket old slot).2.2.2 r
  obtain ⟨hp,hl,hb,he,_,_,ez,zk,kj⟩ := a.ballot row
  subst p l b e
  exact ⟨j,g,h,w,m,z,k,pay,row,ez,zk,kj,pay.bill.actual.cover.before,pay.bill.actual.clocks⟩

#assert_proof_axioms nonemptyMask
#assert_proof_axioms oldPayload
#assert_proof_axioms twoMaxima
#assert_proof_axioms wrap
#assert_proof_axioms everyAccess
#assert_proof_axioms linePack
#print axioms twoMaxima
#print axioms everyAccess
#print axioms linePack
end EveningC.Reuse
