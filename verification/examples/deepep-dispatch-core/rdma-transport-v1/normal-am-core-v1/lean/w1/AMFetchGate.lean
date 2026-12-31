import AMFetchMask
import AMHeld

/-! The queue fetch is the actual Stack.output read in BothReads.
Its identity differs from the host sample. On the canonical model
their membership gates agree, independently of the construction cut.
Only a first-completion hypothesis turns that gate into n ≤ k. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F)
open Entrance
open EveningC (Read)
open _root_.W2.Stream (Posting Issue byCut)
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 65536
set_option maxHeartbeats 23500000

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}

noncomputable def queueRead (z : Supplied u fit h done) (x : Direct.Row v d n) (f : F) :=
  (Stack.output (z.placed.view (rings u h done fit)) d).read x (.output f)

theorem queueNames (z : Supplied u fit h done) (x : Direct.Row v d n) (f : F) :
    let host := DHost.sample (z.observers.host d) x f
    let dev := queueRead z x f
    let out := (z.source.m d).writer x (.output f)
    let val := (u.bytes d).value x f
    host ≠ dev ∧ Read z.source.g.p z.source.g.x dev out val ∧
    Read z.source.g.p z.source.g.x host out val ∧
    ∃ j t l, EvidenceAt z x j t l ∧
      dev = (z.placed.received d).ev j.1 x.r (.fetch j.2 f) ∧
      out = (z.placed.received d).ev j.1 x.r (.emit j.2 f) := by
  obtain ⟨j,t,l,a,_⟩ := entry z x
  obtain ⟨ne,eq,wr,queue,host,_⟩ := bothReads z x a f
  rw [← eq,← wr] at queue
  rw [← wr] at host
  exact ⟨fun id => ne (id.trans eq),queue,host,j,t,l,a,eq,wr⟩

theorem queueOutside (cut : FetchCut.Interior z) (x : Direct.Row v d n) (f : F) :
    FetchCut.Outside z (queueRead z x f) := by
  obtain ⟨_,_,_,j,_,_,_,eq,_⟩ := queueNames z x f
  rw [eq]
  exact cut.fetch d j.1 x.r j.2 f

theorem canonicalInterior (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n) :
    FetchCut.Interior (W2.Rise.model u fit h done) :=
  FetchCut.riseInterior fit h done (W2.Full.Canon.cells u h.cold n)

theorem canonicalFetch (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n) (x : Direct.Row v d n) (f : F) :
    let q := W2.Rise.model u fit h done
    let dev := queueRead q x f
    let host := DHost.sample (q.observers.host d) x f
    host ≠ dev ∧ (q.source.m d).read x (.output f) = host ∧
    FetchCut.Outside q dev ∧ FetchCut.Outside q host ∧
    ∀ k, (W2.Full.prefixAt q k dev ↔ v.Finished k) ∧
      (W2.Full.prefixAt q k dev ↔ W2.Full.prefixAt q k host) := by
  let q := W2.Rise.model u fit h done
  have cut := canonicalInterior u fit h done
  have a := queueOutside cut x f
  have b := cut.host d x.r (x.item.row B d x.r) f
  exact ⟨(queueNames q x f).1,canonicalHost u fit h done d x f,a,b,
    fun k => ⟨a.2 k,(a.2 k).trans (b.2 k).symm⟩⟩

theorem fetchTimes (cut : FetchCut.Interior z) (main : Endpoint z) (host : HostSource z)
    (a : Visit v d n) (p : Posting v) (tick : Issue v → Nat) (f : F) (k : Nat) :
    let old := byCut (raw u.bytes h.cold p tick) k
    let live := W2.Full.prefixAt z k
    let node : Direct.Stage := .output f
    (old (a.readAt p node) ↔ a.clock.finish < k) ∧
    (old (a.writeAt p node) ↔ a.clock.finish < k) ∧
    (live ((z.source.m d).writer a.row node) ↔ a.clock.finish < k) ∧
    (live (queueRead z a.row f) ↔ n ≤ k) ∧
    (live ((z.source.m d).read a.row node) ↔ n ≤ k) ∧
    (live (DHost.sample (z.observers.host d) a.row f) ↔ n ≤ k) := by
  obtain ⟨r,w⟩ := logicalGates a u h.cold p tick (.output f) k
  have complete := (main.progress.first.iff h.cold k).symm
  have sample := (cut.host d a.row.r (a.row.item.row B d a.row.r) f).2 k
  refine ⟨r,w,(deviceGates a z main host (.output f) k).2,
    ((queueOutside cut a.row f).2 k).trans complete,?_,sample.trans complete⟩
  rw [host]
  exact sample.trans complete

#assert_proof_axioms queueNames
#assert_proof_axioms queueOutside
#assert_proof_axioms canonicalInterior
#assert_proof_axioms canonicalFetch
#assert_proof_axioms fetchTimes
#print axioms canonicalFetch
#print axioms fetchTimes
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
