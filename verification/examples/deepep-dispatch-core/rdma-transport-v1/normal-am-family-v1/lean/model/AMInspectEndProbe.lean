import AMInspectEndMask
import AMJoinInspect

/-! A check belongs to exactly one completed visit of the same
reader iff its observed bit is set. The event equality retains the
inspection tick as well as the channel, reader and absolute ticket. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open EveningC.Reuse (Access)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {d c : D} {s : S} {r : R} {j i : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v}
open CommVerify.EventGraph (Execution)
open Native.Joint (Token Readout)
variable {cold : v.state 0 = Pair.initial B}
    {rel : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "ck" => checkMask p d c s r j i
local notation "bit" => Nat.testBit (Execution.readValue X ck) (Fin.val r)
open EveningC.Reuse.Projection (Op)

theorem identifiedProbe (p : Posting v) (act : Access (v.channel c) d s r j .metadata i)
    (a : Visit v d n) :
    EveningC.Identifies a.row c s r j ↔ (probe a p).val = checkMask p d c s r j i := by
  constructor
  · intro id
    have seen : Access (v.channel a.row.item.point.channel) d a.row.item.source a.row.r
        a.row.item.ticket .metadata a.clock.inspect := .inspect a.line.path.inspect
    rw [id.channel,id.sender,id.reader,id.absolute] at seen
    change checkMask p d a.row.item.point.channel a.row.item.source a.row.r
      a.row.item.ticket a.clock.inspect = _
    rw [id.channel,id.sender,id.reader,id.absolute,seen.unique act]
  intro eq
  have name : (d,Op.get a.row.item.point.channel a.row.item.source a.row.r
      a.row.item.ticket .metadata a.clock.inspect .mask) =
      (d,Op.get c s r j .metadata i .mask) := Sum.inl.inj eq
  obtain ⟨ch,src,reader,num,_,_,_⟩ := Op.get.inj (Prod.mk.inj name).2
  exact ⟨ch,src,reader,num⟩

theorem visitOfTaken (cold : v.state 0 = Pair.initial B)
    (take0 : EveningC.Taken v d n c s r j) :
    ∃ a : Visit v d n, EveningC.Identifies a.row c s r j := by
  obtain ⟨k,b,copy,used⟩ := take0
  obtain ⟨t,mem,id⟩ := (B.slice c).atTicket copy.range
  let row : Direct.Row v d n := ⟨r,⟨⟨c,k⟩,s,j,t,b⟩,mem,id,copy,used⟩
  obtain ⟨clock,line⟩ := Output.line cold row.actual
  exact ⟨⟨row,clock,line⟩,rfl,rfl,rfl,rfl⟩

theorem visitOfIdentity {a b : Visit v d n} (left : EveningC.Identifies a.row c s r j)
    (right : EveningC.Identifies b.row c s r j) : a = b := by
  obtain ⟨x,t,l⟩ := a
  obtain ⟨y,w,h0⟩ := b
  have eq : x = y := left.unique right
  subst y
  have same : t = w := l.unique h0
  subst w
  rfl

theorem probeBit (run : LocalRun u cold rel X) (done : v.Finished n)
    (act : Access (v.channel c) d s r j .metadata i) :
    bit = true ↔ ∃ a : Visit v d n, (probe a p).val = ck := by
  rw [(maskControl run done act).2.2.2]
  constructor
  · intro selected
    obtain ⟨a,id⟩ := visitOfTaken cold selected
    exact ⟨a,(identifiedProbe p act a).mp id⟩
  rintro ⟨a,eq⟩
  exact ((identifiedProbe p act a).mpr eq).present

theorem uniqueProbeBit (run : LocalRun u cold rel X) (done : v.Finished n)
    (act : Access (v.channel c) d s r j .metadata i) :
    bit = true ↔ ∃ a : Visit v d n,
      EveningC.Identifies a.row c s r j ∧ (probe a p).val = ck ∧
      ∀ b : Visit v d n, (probe b p).val = ck → b = a := by
  rw [probeBit run done act]
  constructor
  · rintro ⟨a,eq⟩
    have id := (identifiedProbe p act a).mpr eq
    exact ⟨a,id,eq,fun b hit => visitOfIdentity ((identifiedProbe p act b).mpr hit) id⟩
  rintro ⟨a,_,eq,_⟩
  exact ⟨a,eq⟩

#assert_proof_axioms identifiedProbe
#assert_proof_axioms visitOfTaken
#assert_proof_axioms visitOfIdentity
#assert_proof_axioms probeBit
#assert_proof_axioms uniqueProbeBit
#print axioms uniqueProbeBit
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
