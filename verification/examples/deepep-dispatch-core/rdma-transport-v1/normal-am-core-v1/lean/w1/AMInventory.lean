import AMProject
import AMOpenRows
import AMOpenDevice

/-! Every completed stream store is represented by at least one port.
The remaining active logical reads are exactly the metadata inspections.
In particular a skipped cursor is not silently turned into a copy. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F Use)
open EveningC.Reuse (Access ReadsWord)
open EveningC.Reuse (represented)
open _root_.W2.Stream (Posting Event Issue Ended pack load fill pull deposit take store stage emit fetch)
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d c : D} {r : R} {s : S}
    {j i : Nat} (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
    (p : Posting v) (u : DLayout.SharedInput B)
local notation "base" => _root_.W2.Stream.trace u.bytes cold p

include cold done in
theorem visit (x : Issue v) : ∃ a : Visit v x.d n, a.issue = x := by
  have self : Viability.PairedSame v v (x.start+1) := ⟨rfl,fun _ _ => rfl⟩
  let q := Cross.row self done x (Nat.lt_succ_self _)
  obtain ⟨m,l⟩ := line cold q.actual
  exact ⟨⟨q,m,l⟩,rfl⟩

include cold done in
theorem ended (x : Ended v) : ∃ a : Visit v x.issue.d n, a.endAt = x := by
  obtain ⟨a,hit⟩ := visit cold done x.issue
  exact ⟨a,a.endAt.key x hit⟩

def Inspects {p : Posting v} (e : Event p) : Prop :=
  ∃ d c s r j i, Access (v.channel c) d s r j .metadata i ∧
    e = .inl (d,.get c s r j .metadata i .mask)

theorem inspections (x : Event p) (seen : Inspects x) :
    (base).access x = .read ∧ ∀ a : Port v n, a.rd p ≠ x := by
  obtain ⟨d,c,s,r,j,i,yes,rfl⟩ := seen
  constructor
  · change _root_.W2.Open.Landing.access v d (.get c s r j .metadata i .mask) = .read
    rw [_root_.W2.Open.Landing.access,ite_eq_left ⟨yes,.inr ⟨rfl,rfl⟩⟩]
  rintro ⟨d',a,t|f⟩
  · cases t <;> intro h <;> cases h
  · intro h; cases h

include cold done in
theorem landingPort (f : F) (ever : _root_.W2.Open.Landing.Ever v d c s j) :
    ∃ a : Visit v d n, pack p a.issue f = .inl (d,.put c s j f) := by
  obtain ⟨_,_,_,res⟩ := ever
  obtain ⟨x,ch,src,idx⟩ := represented cold done.complete res.member res.ticket
  obtain ⟨t,l⟩ := line cold x.actual
  refine ⟨⟨x,t,l⟩,?_⟩
  change Sum.inl (d,EveningC.Reuse.Projection.Op.put x.item.point.channel x.item.source x.item.ticket f) = _
  rw [ch,src,idx]

include cold done in
theorem copyPort (f : F) (act : Access (v.channel c) d s r j .copy i) :
    ∃ a : Visit v d n, load p a.issue f = .inl (d,.get c s r j .copy i f) := by
  cases act with
  | copy ev =>
    have mod := (copyStep ev).2.2.2.2.2.1
    rw [mod] at ev
    have cp : Copy (v.channel c) d r s j (issued (v.channel c) d r i) i := ⟨ev,rfl⟩
    obtain ⟨x,own,_,start,src,num⟩ := _root_.W2.Stream.actualCopy cp
    obtain ⟨a,ax⟩ := visit cold done x
    simp only [Issue.owner,Prod.mk.injEq] at own
    obtain ⟨dd,ch,rr⟩ := own
    subst d
    exact ⟨a,by rw [ax]; simp only [load,ch,rr,start,src,num]⟩

include done in
theorem stores (e : Event p) : (base).access e = .write ↔ ∃ a : Port v n, a.wr p = e := by
  constructor
  · rcases e with ⟨d,op⟩ | (⟨x,f⟩|⟨x,f⟩) | (⟨x,f⟩|⟨x,t⟩) |
        (⟨x,w⟩|⟨x,w⟩) | (⟨x,f⟩|⟨x,f⟩)
    · change _root_.W2.Open.Landing.access v d op = .write → _
      cases op with
      | put c s j f =>
        rw [_root_.W2.Open.Landing.access]
        split
        · rename_i ever
          obtain ⟨a,hit⟩ := landingPort cold done p f ever
          exact fun _ => ⟨⟨d,a,.data (.rdma f)⟩,hit⟩
        · intro h; contradiction
      | get => rw [_root_.W2.Open.Landing.access]; split <;> intro h <;> contradiction
      | port => intro h; contradiction
    · obtain ⟨a,eq⟩ := visit cold done x
      exact fun _ => ⟨⟨x.d,a,.work f⟩,congrArg (fun i => fill p i f) eq⟩
    · intro h; contradiction
    · obtain ⟨a,eq⟩ := visit cold done x.val
      obtain ⟨t,rfl⟩ := Cross.fields f
      have ix : p.done a.endAt = x := Subtype.ext eq
      exact fun _ => ⟨⟨x.val.d,a,.data (.slot t)⟩,congrArg (fun i => deposit p i t.field) ix⟩
    · intro h; contradiction
    · obtain ⟨a,eq⟩ := ended cold done x
      exact fun _ => ⟨⟨x.issue.d,a,.data (.tile w)⟩,congrArg (fun i => store p i w) eq⟩
    · intro h; contradiction
    · obtain ⟨a,eq⟩ := ended cold done x
      exact fun _ => ⟨⟨x.issue.d,a,.data (.output f)⟩,congrArg (fun i => emit p i f) eq⟩
    · intro h; contradiction
  rintro ⟨a,rfl⟩
  exact (a.logical (FieldOrder.canonical u cold p).1).1.write

include done in
theorem reads (e : Event p) :
    (base).access e = .read ↔ (∃ a : Port v n, a.rd p = e) ∨ Inspects e := by
  constructor
  · rcases e with ⟨d,op⟩ | (⟨x,f⟩|⟨x,f⟩) | (⟨x,f⟩|⟨x,t⟩) |
        (⟨x,w⟩|⟨x,w⟩) | (⟨x,f⟩|⟨x,f⟩)
    · change _root_.W2.Open.Landing.access v d op = .read → _
      cases op with
      | put => rw [_root_.W2.Open.Landing.access]; split <;> intro h <;> contradiction
      | get c s r j op i f =>
        rw [_root_.W2.Open.Landing.access]
        split
        · rename_i valid
          rcases valid with ⟨a,rfl|⟨rfl,rfl⟩⟩
          · obtain ⟨b,hit⟩ := copyPort cold done p f a
            exact fun _ => .inl ⟨⟨d,b,.data (.rdma f)⟩,hit⟩
          · exact fun _ => .inr ⟨d,c,s,r,j,i,a,rfl⟩
        · intro h; contradiction
      | port => intro h; contradiction
    · intro h; contradiction
    · obtain ⟨a,eq⟩ := visit cold done x
      exact fun _ => .inl ⟨⟨x.d,a,.work f⟩,congrArg (fun i => pull p i f) eq⟩
    · intro h; contradiction
    · obtain ⟨a,eq⟩ := ended cold done x
      exact fun _ => .inl ⟨⟨x.issue.d,a,.data (.slot t)⟩,congrArg (fun i => take p i t) eq⟩
    · intro h; contradiction
    · obtain ⟨a,eq⟩ := ended cold done x
      exact fun _ => .inl ⟨⟨x.issue.d,a,.data (.tile w)⟩,congrArg (fun i => stage p i w) eq⟩
    · intro h; contradiction
    · obtain ⟨a,eq⟩ := ended cold done x
      exact fun _ => .inl ⟨⟨x.issue.d,a,.data (.output f)⟩,congrArg (fun i => fetch p i f) eq⟩
  rintro (⟨a,rfl⟩|seen)
  · exact (a.logical (FieldOrder.canonical u cold p).1).1.read
  exact (inspections (n := n) cold p u e seen).1

#assert_proof_axioms visit
#assert_proof_axioms ended
#assert_proof_axioms inspections
#assert_proof_axioms landingPort
#assert_proof_axioms copyPort
#assert_proof_axioms stores
#assert_proof_axioms reads
#print axioms stores
#print axioms reads
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
