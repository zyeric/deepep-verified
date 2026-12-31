import ECReuseWriters
import O1Bytes

/-!
The inspection and copy may be separate reads at a landing slot. Their
writer identities must agree even if the words happen to compare equal.
The mask is recovered before deciding whether a payload access is owed.
All assertions refer to the same concrete program and execution.
-/
namespace EveningC.Reuse
open Q1.Progress Q1.Progress.Output
open Q1.Progress.Native.Joint (Token Ballot Prior)
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Program Execution Consistent)
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
open ForwardCredit (Use)

variable {B : Launch} {v : Pair.Trace B} {c d : D} {r : R} {s : S}
  {n i q t p j amount start lock mark send land : Nat} {op : Use} {f : F}
  {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Direct.Map v d n E A} {z : Sites E} {a : Direct.Bytes B d}

def packet (a : Direct.Bytes B d) (c : D) (s : S) (t : Nat) :=
  let g := (B.slice c).first s + t
  CommVerify.DeepEP.Normal.Chain.unpack (CommVerify.DeepEP.Normal.Chain.packed s (a.src s g) (a.pad s g))

def LandingWords (P : Program E A Nat) (m : Direct.Map v d n E A) (a : Direct.Bytes B d) :=
  ∀ c s q t p, Reserved v d n c s q t p → ∀ f,
    P.access (landing m c s q f) = .write → P.writeValue (landing m c s q f) = packet a c s t f

theorem Handover.word (h : Handover P X m z)
    (layout : LandingLayout P m z) (cold : v.state 0 = Pair.initial B) (ok : Consistent P X)
    (data : LandingWords P m a) (act : Access (v.channel c) d s r q op i)
    (inside : i < n) (field : ReadsWord op f) (origin : Token B c d s t q) :
    X.readValue (z.load c s r q op i f) = packet a c s t f := by
  obtain ⟨t',p,actual,_⟩ := act.reservation cold field.request inside
  have eq := ticketUnique actual.member origin.hit (actual.ticket.trans origin.ticket.symm)
  subst t'
  obtain ⟨read,write,_⟩ := layout.typed c s r q op i act inside f field
  rw [ok.valueAgreement read,h.current layout cold ok act inside field]
  exact data c s q t p actual f write

private theorem check {a : Input} {u : Run a} {slot mask : Nat}
    (ev : u.event d r i = some (.inspect s q slot mask)) :
    slot = q%4 ∧ mask = (a.cfg d r).mask s q := by
  have h {x y} (step : N9.ForwarderBatch.Step (a.cfg d r) x (.inspect s q slot mask) y) :
      slot = q%4 ∧ mask = (a.cfg d r).mask s q := by
    cases step
    exact ⟨rfl,rfl⟩
  exact h (u.emitted ev)

/-- Even before a later wrap or a visible output exists, the inspected
word, logged word and source word agree, including on a miss. -/
theorem Handover.inspected (h : Handover P X m z)
    (layout : LandingLayout P m z) (cold : v.state 0 = Pair.initial B) (ok : Consistent P X)
    (data : LandingWords P m a) {slot mask : Nat}
    (ev : (v.channel c).event d r i = some (.inspect s q slot mask)) (inside : i < n) :
    ∃ t p, Reserved v d n c s q t p ∧ p < i ∧ slot = q%4 ∧
      X.readsFrom (z.load c s r q .metadata i .mask) = landing m c s q .mask ∧
      X.readValue (z.load c s r q .metadata i .mask) = mask ∧
      mask = (B.mask s d ((B.slice c).first s + t)).val ∧
      mask.testBit r.val = ((B.slice c).cfg d r).routed s q := by
  have act : Access (v.channel c) d s r q .metadata i := .inspect ev
  have field : ReadsWord .metadata .mask := .inr ⟨rfl,rfl⟩
  obtain ⟨t,p,installed,lt⟩ := act.reservation cold field.request inside
  have id : Token B c d s t q := Native.Joint.token installed.member installed.ticket
  obtain ⟨index,value⟩ := check ev
  have logged : mask = (B.mask s d ((B.slice c).first s + t)).val := by
    rw [value,← id.ticket]
    exact Native.maskOf id.hit r
  have wire := (CommVerify.DeepEP.Normal.Chain.Packed.masked s _ (a.pad s ((B.slice c).first s+t)) (a.legal s _ id.index)).trans
    (a.matchesMask s _ id.index)
  refine ⟨t,p,installed,lt,index,h.current layout cold ok act inside field,?_,logged,?_⟩
  · exact (h.word layout cold ok data act inside field id).trans (wire.trans logged.symm)
  · rw [logged,id.route r]

/-- At a release protecting this ticket, the real inspected value
determines the complete set of necessary operations for this reader.
On a hit the copy rereads the same writer and every source field. -/
theorem Handover.choice (h : Handover P X m z)
    (layout : LandingLayout P m z) (cold : v.state 0 = Pair.initial B) (ok : Consistent P X)
    (data : LandingWords P m a)
    (old : Prior B c (v.channel c) d s q j amount t start lock mark send land)
    (inside : j < n) (r : R) :
    ∃ b e report k, Ballot (v.channel c) d s r q amount j send land b e report k ∧
      X.readsFrom (z.load c s r q .metadata b .mask) = landing m c s q .mask ∧
      X.readValue (z.load c s r q .metadata b .mask) =
        (B.mask s d ((B.slice c).first s+t)).val ∧
      ((X.readValue (z.load c s r q .metadata b .mask)).testBit r.val = false →
        Native.Skips (v.channel c) d r s e q ∧
        ∀ op i, Access (v.channel c) d s r q op i → op = .metadata ∧ i = b) ∧
      ((X.readValue (z.load c s r q .metadata b .mask)).testBit r.val = true →
        ∃ i, b < i ∧ i < e ∧ e < report ∧ report < k ∧ k < j ∧
          Access (v.channel c) d s r q .copy i ∧ Access (v.channel c) d s r q .wait e ∧
          X.readsFrom (z.load c s r q .copy i .mask) =
            X.readsFrom (z.load c s r q .metadata b .mask) ∧
          ∀ f, X.readsFrom (z.load c s r q .copy i f) = landing m c s q f ∧
            X.readValue (z.load c s r q .copy i f) = packet a c s t f) := by
  obtain ⟨b,e,report,k,row⟩ := old.rows r
  obtain ⟨ev,skip,copy⟩ := row.record old.identity
  have time := row.path.clocks
  obtain ⟨rk,kj⟩ := row.decision
  obtain ⟨_,_,_,_,_,rf,mask,_⟩ := h.inspected layout cold ok data ev (by omega)
  refine ⟨b,e,report,k,row,rf,mask,?_,?_⟩
  · rw [mask]
    intro off
    refine ⟨skip off,?_⟩
    intro op i act
    have hit := act.demand row.path c
    cases op with
    | metadata => exact ⟨rfl,act.unique (.inspect ev)⟩
    | copy | wait =>
      have no := (old.identity.route r).trans off
      exact (Bool.false_ne_true (no.symm.trans hit)).elim
  · rw [mask]
    intro on
    obtain ⟨i,bi,ie,cpy,wait⟩ := copy on
    obtain ⟨_,event⟩ := cpy.2.2
    have act : Access (v.channel c) d s r q .copy i := .copy event
    have live : i < n := by omega
    refine ⟨i,bi,ie,time.2.2.2.1,rk,kj,act,.wait wait.2.2,?_,fun f => ?_⟩
    · rw [rf]
      exact h.current layout cold ok act live (.inl rfl)
    · exact ⟨h.current layout cold ok act live (.inl rfl),
        h.word layout cold ok data act live (.inl rfl) old.identity⟩

#assert_proof_axioms Handover.word
#assert_proof_axioms Handover.inspected
#assert_proof_axioms Handover.choice
#print axioms Handover.choice
end EveningC.Reuse
