import W2Stream
import ECPath

/-! Eliminate observations as premises. Each read source follows from
time order plus complete competition at that address, for any consistent
execution of a single prefix. A write does not require a future read. -/
namespace W2.Stream
open Q1.Progress Q1.Progress.Output
open CommVerify.DeepEP.Normal (F Use XWord Q)
open EveningC.SerialCut
open CommVerify.EventGraph (Execution Consistent Program)
open EveningC (Read readOf)
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384
variable {B : Launch} {v : Pair.Trace B} {n : Nat}
  {a : ∀ d, Direct.Bytes B d} {cold : v.state 0 = Pair.initial B} {p : Posting v}
  {X : Execution (Event p) Nat} (ok : Consistent (prefixAt a cold p n) X)
local notation "s0" => trace a cold p
local notation "P0" => prefixAt a cold p n

include ok

theorem forced {r : Event p} (rd : (P0).access r = .read) :
    Read P0 X r ((s0).fromWrite r) ((s0).value ((s0).fromWrite r)) := by
  obtain ⟨ret,access⟩ := Mask.rd.mp rd
  have h := spans a cold p
  obtain ⟨id,val⟩ := forcedAt h ok access ret.2
  have wr := (restriction h n).rfIsWrite rd
  exact readOf ok rd (ok.programOrderCausal
    ⟨(Mask.wr.mp wr).1,ret,(h.spans _ access).supply⟩) id val

theorem input (i : Issue v) (inside : i.start < n) (f : F) :
    Read P0 X (load p i f) (pack p i f) (i.word a f) ∧
    Read P0 X (pull p i f) (fill p i f) (i.word a f) ∧
    X.cause (load p i f) (fill p i f) := by
  obtain ⟨l,b,u⟩ := live (n := n) a cold p i f
  have left := forced ok (l.mpr inside)
  have right := forced ok (u.mpr inside)
  rw [← loadData a cold p i f]
  refine ⟨left,?_,ok.programOrderCausal
    ⟨(Mask.rd.mp (l.mpr inside)).1,(Mask.wr.mp (b.mpr inside)).1,.inr ⟨rfl,Nat.lt_succ_self 0⟩⟩⟩
  rw [loadData]
  exact right

theorem onPeer (i : p.Written) (inside : p.tick i.val < n) (f : F) :
    (P0).access (deposit p i f) = .write ∧
    X.cause (pull p i.val f) (deposit p i f) ∧
    (P0).writeValue (deposit p i f) = X.readValue (pull p i.val f) := by
  have wr := (posted a cold p i f).mpr inside
  have le := p.lower i.val i.property
  have mid := (input ok i.val (Nat.lt_of_le_of_lt le inside) f).2.1
  refine ⟨wr,ok.programOrderCausal ⟨(Mask.rd.mp mid.read).1,(Mask.wr.mp wr).1,?_⟩,mid.loaded.symm⟩
  change lt (2*i.val.start,2) (2*p.tick i.val,3)
  unfold lt
  omega

theorem observed (e : Ended v) (inside : e.last < n) (u : Use) (w : XWord) (f : F) :
    Read P0 X (take p e u) (deposit p (p.done e) u.field) (e.issue.word a u.field) ∧
    Read P0 X (stage p e w) (store p e w) (e.issue.word a (.x w)) ∧
    Read P0 X (fetch p e f) (emit p e f) (e.result a f) := by
  obtain ⟨r,_,b,_,z⟩ := receiver (n := n) a cold p e u w f
  exact ⟨forced ok (r.mpr inside),forced ok (b.mpr inside),forced ok (z.mpr inside)⟩

theorem operations (e : Ended v) (inside : e.last < n) (w : XWord) (f : F) :
    (P0).writeValue (store p e w) = X.readValue (take p e (.x w)) ∧
    (P0).writeValue (emit p e f) = Q.compute ((a e.issue.d).input e.issue.r)
      (fun u => X.readValue (take p e u)) (fun b => X.readValue (stage p e b)) f ∧
    X.cause (take p e (.x w)) (store p e w) ∧ X.cause (stage p e w) (emit p e f) := by
  have h := observed ok e inside (.x w) w f
  have u := funext fun t => (observed ok e inside t w f).1.loaded
  have b := funext fun t => (observed ok e inside (.x w) t f).2.1.loaded
  refine ⟨h.1.loaded.symm,?_,ok.programOrderCausal
    ⟨(Mask.rd.mp h.1.read).1,(Mask.wr.mp h.2.1.write).1,?_⟩,
    ok.programOrderCausal ⟨(Mask.rd.mp h.2.1.read).1,(Mask.wr.mp h.2.2.write).1,?_⟩⟩
  · rw [u,b]
    rfl
  · exact .inr ⟨rfl,Nat.succ_pos _⟩
  exact .inr ⟨rfl,Nat.lt_succ_self _⟩

omit ok in
theorem result {d : D} (x : Direct.Row v d n) {t : Clocks} (l : EveningC.At x t)
    (a : ∀ d, Direct.Bytes B d) :
    let i : Issue v := ⟨d,x.r,x.item,x.actual.member,x.actual.locate,x.actual.action⟩
    let e : Ended v := ⟨i,t,⟨n,l⟩⟩
    e.result a = (a d).value x := (a d).compute x

#assert_proof_axioms forced
#assert_proof_axioms input
#assert_proof_axioms onPeer
#assert_proof_axioms observed
#assert_proof_axioms operations
#assert_proof_axioms result
end W2.Stream
