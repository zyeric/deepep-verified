import ECReuseLanding
import O1Handoff

/-!
A larger *external* landing plane can include writers whose output is
not consumed at this prefix. Every relevant read is an actual inspection
or copy request. Use a completed payload access of an older generation
to order that writer, and every necessary reader to exclude a later one.
The assumptions below bind control events to actual local or synchronizing
links of the given graph. None follows just from a clock inequality.
-/
namespace EveningC.Reuse
open Q1.Progress Q1.Progress.Output
open Q1.Progress.Output.Direct (Row Link)
open Q1.Progress.Native.Joint (Permitted Ballot)
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Program Execution Consistent)
open ForwardCredit (Use)

variable {B : Launch} {v : Pair.Trace B} {c d : D} {r : R} {s : S}
  {a : Input} {u : Run a} {n i q q' t p : Nat} {op : Use} {f : F}
  {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Direct.Map v d n E A}

/-- A metadata check reads one word. The copy includes that word again.
The full wait itself is never an extra payload read. -/
def ReadsWord (op : Use) (f : F) := op = .copy ∨ (op = .metadata ∧ f = .mask)

theorem ReadsWord.request (h : ReadsWord op f) : op ≠ .wait := by
  rcases h with rfl|⟨rfl,_⟩ <;> decide

structure Reserved (v : Pair.Trace B) (d : D) (n : Nat) (c : D) (s : S)
    (q t p : Nat) : Prop where
  before : p < n
  pack : CreditBridge.Pack (v.channel c) s t p
  member : t ∈ (B.slice c).tokens d s
  ticket : (B.slice c).ticket d s t = q

theorem Access.arrived (cold : u.state 0 = World.initial a)
    (act : Access u d s r q op i) (req : op ≠ .wait) :
    q < Extra.Fifo.landed u d s i := by
  cases act with
  | inspect ev => exact beforeInspect ev
  | copy ev =>
    have eq := (copyStep ev).2.2.2.2.2.1
    rw [eq] at ev
    have copy : Copy u d r s q (issued u d r i) i := ⟨ev,rfl⟩
    obtain ⟨b,lt,_,inspect⟩ := copy.inspect cold
    exact Nat.lt_of_lt_of_le (beforeInspect inspect)
      ((u.grows (Nat.le_of_lt lt)).link d s).published
  | wait => exact (req rfl).elim

theorem Access.reservation (cold : v.state 0 = Pair.initial B)
    (act : Access (v.channel c) d s r q op i) (req : op ≠ .wait) (inside : i < n) :
    ∃ t p, Reserved v d n c s q t p ∧ p < i := by
  have init := Native.coldChannel v cold c
  obtain ⟨_,_,_,_,_,bound,ready,_⟩ := Native.chain ((v.channel c).reached i) d r s
  have seen := Nat.lt_of_lt_of_le (act.arrived init req) (Nat.le_trans bound ready)
  obtain ⟨t,p,k,z,lt,history⟩ :=
    Native.Joint.ready init (CreditBridge.safe (v.channel c) init i) seen
  have steps := history.order
  exact ⟨t,p,⟨by omega,history.pack,history.token,history.identity⟩,by omega⟩

def landing (m : Direct.Map v d n E A) (c : D) (s : S) (q : Nat) (f : F) :=
  m.write (.rdma c s (q%4) f) q

/-- The destination and prefix are fixed once per interpretation.
The request time, reader, kind, original source and absolute ticket
identify each access. Control events may be shared by several tickets. -/
structure Sites (E : Type) where
  load : D → S → R → Nat → Use → Nat → F → E
  close : D → R → Nat → E
  report : D → S → R → Nat → E
  vote : D → S → R → Nat → E
  issue : D → S → Nat → E
  applyAt : D → S → Nat → E
  sample : D → S → Nat → E

variable {z : Sites E}

/-- Local provider obligations. In 'vote' the release can lead through
a later report or retirement. In 'pay' the application is a *cover* of
the sampled amount. A provider must show the actual path, including
any needed matched RF, instead of equating those values unconditionally. -/
structure Handover (P : Program E A Nat) (X : Execution E Nat)
    (m : Direct.Map v d n E A) (z : Sites E) : Prop where
  supply : ∀ c s r q op i, Access (v.channel c) d s r q op i → i < n →
    ∀ f, ReadsWord op f → Link P X (landing m c s q f) (z.load c s r q op i f)
  finish : ∀ c s r q grant send land b e report,
    Native.Sequence (v.channel c) d s r q grant send land b e report → report < n →
    ∀ op i, Native.Occurs (v.channel c) d r s i q op → b ≤ i → i < e →
    ∀ f, ReadsWord op f →
      Link P X (z.load c s r q op i f) (z.close c r e) ∧
      Link P X (z.close c r e) (z.report c s r report)
  vote : ∀ c s r q amount grant send land b e report k,
    Ballot (v.channel c) d s r q amount grant send land b e report k → grant < n →
      Link P X (z.report c s r report) (z.vote c s r k) ∧
      Link P X (z.vote c s r k) (z.issue c s grant)
  pay : ∀ c s t p grant applyAt read request amount,
    Permitted B c (v.channel c) d s t p grant applyAt read request amount → p < n →
      Link P X (z.issue c s grant) (z.applyAt c s applyAt) ∧
      Link P X (z.applyAt c s applyAt) (z.sample c s read) ∧
      ∀ f, P.access (landing m c s ((B.slice c).ticket d s t) f) = .write →
        Link P X (z.sample c s read) (landing m c s ((B.slice c).ticket d s t) f)

theorem Handover.afterRead (h : Handover P X m z) (cold : v.state 0 = Pair.initial B)
    (act : Access (v.channel c) d s r q op i) (field : ReadsWord op f)
    (next : Reserved v d n c s q' t p) (old : q < q') (slot : q%4 = q'%4)
    (written : P.access (landing m c s q' f) = .write) :
    Link P X (z.load c s r q op i f) (landing m c s q' f) := by
  rw [← next.ticket] at old slot written ⊢
  obtain ⟨g,a,l,w,amount,pay⟩ := wrap cold next.pack next.member old slot
  obtain ⟨_,_,_,_,send,land,b,e,report,k,_,row,_,ev,_,_,_,bi,_,strict,_,rk,kg,ga,al,lp,_⟩ :=
    everyAccess pay old slot act
  have pn := next.before
  obtain ⟨finish,publish⟩ :=
    h.finish c s r q g send land b e report row.path (by omega) op i ev bi
      (strict field.request) f field
  obtain ⟨vote,issue⟩ := h.vote c s r q amount g send land b e report k row (by omega)
  obtain ⟨applyAt,sample,write⟩ := h.pay c s t p g a l w amount pay pn
  exact .trans finish (.trans publish (.trans vote (.trans issue
    (.trans applyAt (.trans sample (write f written))))))

theorem Handover.beforeWrite (h : Handover P X m z) (cold : v.state 0 = Pair.initial B)
    (next : Reserved v d n c s q' t p) (old : q < q') (slot : q%4 = q'%4) (f : F)
    (written : P.access (landing m c s q' f) = .write) :
    Link P X (landing m c s q f) (landing m c s q' f) := by
  have lt : q < (B.slice c).ticket d s t := by rw [next.ticket]; exact old
  have same : q%4 = (B.slice c).ticket d s t%4 := by rw [next.ticket]; exact slot
  obtain ⟨g,a,l,w,amount,pay⟩ := wrap cold next.pack next.member lt same
  obtain ⟨_,_,_,_,_,_,_,prior⟩ := pay.earlier q lt same
  obtain ⟨r,_,i,_,_,_,_,copy,_,_,_,ie,er,rk,kg⟩ := oldPayload prior
  have act : Access (v.channel c) d s r q .copy i := .copy copy.event
  have ga := pay.bill.actual.cover.before
  have times := pay.bill.actual.clocks
  have pn := next.before
  exact .trans (h.supply c s r q .copy i act (by omega) f (.inl rfl))
    (h.afterRead cold act (.inl rfl) next old slot written)

/-- Only a writer that really participates in a read is required to have
the active writer type. Other installed-but-not-yet-delivered packets
do not manufacture a physical event. The converse still covers *all*
actual aliasing writes of the supplied finite program. -/
structure LandingLayout (P : Program E A Nat) (m : Direct.Map v d n E A) (z : Sites E) : Prop where
  typed : ∀ c s r q op i, Access (v.channel c) d s r q op i → i < n →
    ∀ f, ReadsWord op f →
      P.access (z.load c s r q op i f) = .read ∧ P.access (landing m c s q f) = .write ∧
      ¬ P.initializes (landing m c s q f) ∧
      P.address (z.load c s r q op i f) = m.addr (.rdma c s (q%4) f) ∧
      P.address (landing m c s q f) = m.addr (.rdma c s (q%4) f)
  cover : ∀ c s q f w, P.access w = .write → P.address w = m.addr (.rdma c s (q%4) f) →
    P.initializes w ∨ ∃ q' t p, Reserved v d n c s q' t p ∧ q%4 = q'%4 ∧ w = landing m c s q' f

theorem Handover.current (h : Handover P X m z)
    (layout : LandingLayout P m z) (cold : v.state 0 = Pair.initial B) (ok : Consistent P X)
    (act : Access (v.channel c) d s r q op i) (inside : i < n) (field : ReadsWord op f) :
    X.readsFrom (z.load c s r q op i f) = landing m c s q f := by
  obtain ⟨_,_,now,_⟩ := act.reservation cold field.request inside
  obtain ⟨load,writer,ordinary,src,dst⟩ := layout.typed c s r q op i act inside f field
  apply ok.readsFromUnique load ((h.supply c s r q op i act inside f field).cause ok)
  intro w type addr
  have same := addr.trans src
  have location := same.trans dst.symm
  rcases layout.cover c s q f w type same with initial | ⟨q',_,_,other,slot,rfl⟩
  · exact .inr (.inl (ok.initializationCoherent type writer location initial ordinary))
  rcases Nat.lt_trichotomy q' q with lt | eq | gt
  · exact .inr (.inl (ok.causalWritesCoherent type writer location
      ((h.beforeWrite cold now lt slot.symm f writer).cause ok)))
  · subst q'; exact .inl rfl
  · exact .inr (.inr ((h.afterRead cold act field other gt slot type).cause ok))

/-- At a consumed row, identify exactly which copy and field the Direct
map means. No extraction of a stricter consumed-only Plane is claimed. -/
theorem Handover.consumed (h : Handover P X m z)
    (layout : LandingLayout P m z) (cold : v.state 0 = Pair.initial B) (ok : Consistent P X)
    (x : Row v d n) (f : F)
    (aligned : z.load x.item.point.channel x.item.source x.r x.item.ticket .copy x.item.clock f =
       m.read x (.rdma f)) :
    X.readsFrom (m.read x (.rdma f)) = m.writer x (.rdma f) := by
  obtain ⟨a,row⟩ := line cold x.actual
  have time := row.ordered
  have tick := row.action
  have inside : x.item.clock < n := by omega
  rw [← aligned]
  exact h.current layout cold ok (.copy x.actual.action.event) inside (.inl rfl)

#assert_proof_axioms Access.arrived
#assert_proof_axioms Access.reservation
#assert_proof_axioms Handover.afterRead
#assert_proof_axioms Handover.beforeWrite
#assert_proof_axioms Handover.current
#assert_proof_axioms Handover.consumed
#print axioms Handover.afterRead
#print axioms Handover.current
end EveningC.Reuse
