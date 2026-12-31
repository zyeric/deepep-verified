import LWLine
import LWPacketBounds

/-! Four ways into a single receipt. All witnesses use the supplied
graph and the original two clock projections. No choice of a model or a
reference graph is permitted in this direction. -/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D} {r : R}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
    (q : Supplied u fit h done)

def Selects (q : Supplied u fit h done) (d : D) (r : R) (p : Item → Prop) :=
  ∃ e, ∃ a : Actual v d r n e, p e ∧ Entry q (d := d) ⟨r,e,a⟩ ∧
    ∀ y, Actual v d r n y → p y → y = e

theorem select (p : Item → Prop) :
    Selects q d r p ↔
      ∃ e, Actual v d r n e ∧ p e ∧ ∀ y, Actual v d r n y → p y → y = e := by
  constructor
  · rintro ⟨e,a,eq,_,unique⟩
    exact ⟨e,a,eq,unique⟩
  · rintro ⟨e,a,eq,unique⟩
    exact ⟨e,a,eq,entry q (d := d) ⟨r,e,a⟩,unique⟩

/-- The event from an arbitrary B observation is the very event in
the new receipt, including the later stop and the original read clock. -/
theorem byEvent (d : D) (r : R) (j : (channels u h done fit d).plan.Event r) :
    ∃ e, ∃ a : Actual v d r n e, ∃ w k,
      EvidenceAt q (d := d) ⟨r,e,a⟩ j w k ∧
      ∀ y, ∀ b : Actual v d r n y, ∀ t l,
        EvidenceAt q (d := d) ⟨r,y,b⟩ j t l → y = e ∧ t = w ∧ l = k := by
  let b := channels u h done fit d
  obtain ⟨e,a,matchJ,only⟩ := (b.aligned r).backward j
  obtain ⟨i,w,k,p,_⟩ := entry q (d := d) ⟨r,e,a⟩
  have same : i = j := Safe.Credit.keyUnique b.plan _ _
    (p.mirror.fields.matched.2.2.2.1.symm.trans matchJ.2.2.2.1)
  subst i
  refine ⟨e,a,w,k,p,?_⟩
  intro y obs t l other
  have equal := only y obs other.mirror.fields.matched
  subst y
  exact ⟨rfl,(EvidenceAt.unique q other p).2⟩

theorem byTicket (d c : D) (s : S) (r : R) (i : Nat) :
    i < (B.slice c).total d s ∧ ((B.slice c).cfg d r).routed s i = true ↔
    ∃ x : Direct.Row v d n, EveningC.Identifies x c s r i ∧ Entry q x ∧
      ∀ y, EveningC.Identifies y c s r i → y = x := by
  have test := (q.source.provider d).routed done.complete c s r i
  constructor
  · intro hit
    obtain ⟨x,name,_,only⟩ := test.mp hit
    exact ⟨x,name,entry q x,only⟩
  · rintro ⟨x,name,_,only⟩
    exact test.mpr ⟨x,name,(q.source.provider d).audit x,only⟩

structure OutputAt (q : Supplied u fit h done) : Prop where
  checked : q.Checked
  indexed : q.Indexed
  publicFacts : q.Public
  original : ∀ d, Output.Evening.Original (channels u h done fit d)
  widths : Within B
  itemWidth : ∀ d r k e, Actual v d r k e →
    e.ticket < 357913936 ∧ e.point.index < 44739242 ∧ e.row B d r < 44739242
  empty : EmptyQueues v n
  support : Footprint q
  experts : u.Routed ↔ ByExpert q
  signed : SignedHost q
  allRows : ∀ d, ∀ x : Direct.Row v d n, Entry q x
  key : ∀ d r s t, wants B d r s t ↔ Selects q d r (fun e => e.key B = (s,t))
  dense : ∀ d r i, i < (Output.keys B d r).length ↔ Selects q d r (fun e => e.row B d r = i)
  event : ∀ d r, ∀ j : (channels u h done fit d).plan.Event r,
    ∃ e, ∃ a : Actual v d r n e, ∃ w k, EvidenceAt q (d := d) ⟨r,e,a⟩ j w k ∧
      ∀ y, ∀ obs : Actual v d r n y, ∀ t l,
        EvidenceAt q (d := d) ⟨r,y,obs⟩ j t l → y = e ∧ t = w ∧ l = k
  ticket : ∀ d c s r i,
    i < (B.slice c).total d s ∧ ((B.slice c).cfg d r).routed s i = true ↔
    ∃ x : Direct.Row v d n, EveningC.Identifies x c s r i ∧ Entry q x ∧
      ∀ y, EveningC.Identifies y c s r i → y = x

theorem output : OutputAt q := by
  have cut := atCut h.cold done
  exact ⟨q.checked,q.byKey,q.exported,Entrance.origin u h done fit,(within_iff B).mpr fit,
    fun _ _ _ _ => ((within_iff B).mpr fit).item,emptyQueues cut,footprint q,byExpert_iff q,signedHost q,fun _ => entry q,
    fun d r s t => ((cut.rows d r).delivery s t).trans (select q _).symm,
    fun d r i => ((cut.rows d r).rows i).trans (select q _).symm,byEvent q,byTicket q⟩

#assert_proof_axioms select
#assert_proof_axioms byEvent
#assert_proof_axioms byTicket
#assert_proof_axioms output
#print axioms output
end Q1.Progress.Output.Dispatch.Late
