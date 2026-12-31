import LWPrefixData

/-! One q. On the logical side, quantify the posting rule and any
consistent execution of each finite prefix. On the supplied side, keep
the actual row, clocks, B.emit and both observed RF endpoints. -/
namespace Q1.Progress.Output.Dispatch.Late.PrefixData
open CommVerify.DeepEP.Normal (F Use XWord Q)
open CommVerify.EventGraph (Execution Consistent)
open Entrance
open _root_.W2.Stream
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 65536
set_option maxHeartbeats 8200000

variable {B : Launch} {v : Pair.Trace B} {m n : Nat} {d : D}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n}
    (q : Supplied u fit h done) (p : Posting v) (x : Direct.Row v d n)
    {j : (channels u h done fit d).plan.Event x.r} {w : Clocks} {t : Nat}

def Copies :=
  let i := issuedRow x
  (∀ k f, ((prefixAt u.bytes h.cold p k).access (_root_.W2.Stream.load p i f) = .read ↔ i.start < k) ∧
    ((prefixAt u.bytes h.cold p k).access (fill p i f) = .write ↔ i.start < k)) ∧
  ∀ k, i.start < k → ∀ X : Execution (Event p) Nat, Consistent (prefixAt u.bytes h.cold p k) X →
    ∀ f, X.readsFrom (pull p i f) = fill p i f ∧
      q.source.g.x.readsFrom (q.source.read d x f) = q.source.write d x f ∧
      X.readValue (pull p i f) = q.source.g.x.readValue (q.source.read d x f) ∧
      X.readValue (_root_.W2.Stream.load p i f) = q.source.g.x.readValue ((q.source.m d).read x (.rdma f))

theorem copies : Copies q p x := by
  constructor
  · intro k f
    have tick := _root_.W2.Stream.live (n := k) u.bytes h.cold p (issuedRow x) f
    exact ⟨tick.1,tick.2.1⟩
  intro k early X ok f
  exact _root_.W2.Stream.copyAgreement q ok x early f

def Tracks (ev : EvidenceAt q x j w t) :=
  let e := endedRow x ev.path.batch.line
  let g := q.source.g.x
  let z := q.placed.view (rings u h done fit)
  let key := x.item.key B
  Copies q p x ∧
  (∀ k f, ((prefixAt u.bytes h.cold p k).access (fetch p e f) = .read ↔ w.finish < k)) ∧
  ∀ k, w.finish < k → ∀ X : Execution (Event p) Nat, Consistent (prefixAt u.bytes h.cold p k) X →
    ∀ op : Use, ∀ b : XWord, ∀ f : F,
      let sample := DHost.sample (q.observers.host d) x f
      let outputEvent := (z.port d).capture.ev j.1 x.r (.emit j.2 f)
      X.readValue (_root_.W2.Stream.take p e op) = g.readValue ((q.source.m d).read x (.slot op)) ∧
      X.readValue (_root_.W2.Stream.stage p e b) = g.readValue ((q.source.m d).read x (.tile b)) ∧
      (prefixAt u.bytes h.cold p k).writeValue (_root_.W2.Stream.emit p e f) =
        Q.compute ((u.bytes d).input x.r)
          (fun op' => X.readValue (_root_.W2.Stream.take p e op')) (fun b' => X.readValue (_root_.W2.Stream.stage p e b')) f ∧
      X.readsFrom (fetch p e f) = _root_.W2.Stream.emit p e f ∧
      g.readsFrom sample = outputEvent ∧ g.readsFrom ((q.source.m d).read x (.output f)) = outputEvent ∧
      X.readValue (fetch p e f) = g.readValue sample ∧
      X.readValue (fetch p e f) = Q.spec ((u.bytes d).input x.r) key.1 key.2 f ∧
      Lookup.answer q.observers d x.r key.1 key.2 f = some (X.readValue (fetch p e f))

theorem tracks (ev : EvidenceAt q x j w t) : Tracks q p x ev := by
  let e := endedRow x ev.path.batch.line
  refine ⟨copies q p x,?_,?_⟩
  · intro k f
    have timing := _root_.W2.Stream.receiver (n := k) u.bytes h.cold p e (.x 0) 0 f
    exact timing.2.2.2.2
  intro k inside X ok op b f
  obtain ⟨slot,tile,rf,_,matchHost,_⟩ :=
    _root_.W2.Stream.finishAgreement q ok x ev.path.batch.line inside op b f
  have opVal := (_root_.W2.Stream.operations ok e inside b f).2.1
  obtain ⟨_,host,device,_,spec,publicValue⟩ := ev.readback f
  exact ⟨slot,tile,opVal,rf,host,device,matchHost,matchHost.trans spec,
    publicValue.trans (congrArg some matchHost.symm)⟩

def Joined (m : Nat) (q : Supplied u fit h done) :=
  ∀ d, ∀ a : Direct.Row v d n,
    ∃ i s l, ∃ ev : EvidenceAt q a i s l, s.finish < m ∧
      (∀ i' s' l', EvidenceAt q a i' s' l' → i' = i ∧ s' = s ∧ l' = l) ∧
      ∀ rule : Posting v, Tracks q rule a ev

theorem joined (first : First v m) : Joined m q := by
  intro d a
  obtain ⟨i,s,l,ev,only⟩ := entry q a
  have firstLine := CompletedCuts.observed (atCut h.cold done)
    (atCut h.cold first.1) ev.path.batch.line
  exact ⟨i,s,l,ev,firstLine.ended,only,fun rule => tracks q rule a ev⟩

#assert_proof_axioms copies
#assert_proof_axioms tracks
#assert_proof_axioms joined
#print axioms joined
end Q1.Progress.Output.Dispatch.Late.PrefixData
