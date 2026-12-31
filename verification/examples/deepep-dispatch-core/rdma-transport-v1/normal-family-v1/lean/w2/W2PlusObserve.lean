import W2PlusHosts
import W2Bridge

/-! The observable bridge to the independent open stream is also true
of a *restricted* calendar. In particular a fetch in the open stream
compares to the emit's write value, not to an inactive host read. -/
namespace Q1.Progress.Output.Dispatch.W2.Full
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open _root_.W2.Mask (program execution rd wr)
open _root_.W2.Stream (Posting Event issuedRow endedRow copyAgreement finishAgreement)
set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {d : D} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n} {q : Supplied u fit h done}
    {p : Posting v} {X : Execution (Event p) Nat}

def ReadAt (q : Supplied u fit h done) (k : Nat) (i : q.source.g.E) (value : Nat) :=
  let P := program q.source.g.p (prefixAt q k)
  let Y := execution q.source.g.x (prefixAt q k)
  P.access i = .read ∧ Y.readValue i = value ∧
  Y.readsFrom i = q.source.g.x.readsFrom i ∧
  P.access (Y.readsFrom i) = .write ∧ P.writeValue (Y.readsFrom i) = value

theorem observedAt (ok : AllCuts q) (i : q.source.g.E) (z : Nat)
    (live : prefixAt q k i) (read : q.source.g.p.access i = .read)
    (out : z = q.source.g.x.readValue i) : ReadAt q k i z := by
  have test := ok.family.check k
  have get : (program q.source.g.p (prefixAt q k)).access i = .read := rd.mpr ⟨live,read⟩
  exact ⟨get,out.symm,rfl,test.rfIsWrite get,(test.valueAgreement get).symm.trans out.symm⟩

variable (ok : AllCuts q) (xs : Consistent (_root_.W2.Stream.prefixAt u.bytes h.cold p k) X)
include ok xs

theorem loads (x : Direct.Row v d n) {t : Clocks} (l : EveningC.At x t) (lt : t.copy < k)
    (f : F) :
    let i := issuedRow x
    ReadAt q k ((q.source.m d).read x (.rdma f)) (X.readValue (_root_.W2.Stream.load p i f)) ∧
    ReadAt q k (q.source.read d x f) (X.readValue (_root_.W2.Stream.pull p i f)) ∧
    (execution q.source.g.x (prefixAt q k)).readsFrom (q.source.read d x f) = q.source.write d x f := by
  have ev := copyAgreement q xs x (l.action ▸ lt) f
  have kept (op : Op) (eq : op.tick t = t.copy) : prefixAt q k (op.event q.source x) :=
    (ok.family.exactAt _ _ (.inr ⟨d,x,t,l,op,rfl,eq.symm⟩) k).mpr lt
  have maps := q.source.provider d
  exact ⟨observedAt ok _ _ (kept (.load f) rfl) ((maps.memory.rdma f).reader x) ev.2.2.2,
    observedAt ok _ _ (kept (.pull f) rfl) (maps.flight.buffer.load x f) ev.2.2.1, ev.2.1⟩

theorem atFinish (x : Direct.Row v d n) {t : Clocks} (l : EveningC.At x t)
    (lt : t.finish < k) (op : Use) (w : XWord) (f : F) :
    let e := endedRow x l
    let emit := ((q.source.m d).writer x (.output f))
    let P := program q.source.g.p (prefixAt q k)
    let answer := X.readValue (_root_.W2.Stream.fetch p e f)
    ReadAt q k ((q.source.m d).read x (.slot op)) (X.readValue (_root_.W2.Stream.take p e op)) ∧
    ReadAt q k ((q.source.m d).read x (.tile w)) (X.readValue (_root_.W2.Stream.stage p e w)) ∧
    P.access emit = .write ∧ P.writeValue emit = answer ∧ answer = (u.bytes d).value x f := by
  have ev := finishAgreement q xs x l lt op w f
  have kept (mark : Op) (eq : mark.tick t = t.finish) :
      prefixAt q k (mark.event q.source x) :=
    (ok.family.exactAt _ _ (.inr ⟨d,x,t,l,mark,rfl,eq.symm⟩) k).mpr lt
  have mem := (q.source.provider d).memory
  obtain ⟨same,tick⟩ := W2PO.Sparse.Window.allRows q d x l f
  have hit := (ok.family.exactAt _ _ (.inl tick) k).mpr lt
  refine ⟨observedAt ok _ _ (kept (.slot op) rfl) ((mem.slot op).reader x) ev.1,
    observedAt ok _ _ (kept (.tile w) rfl) ((mem.tile w).reader x) ev.2.1,
    wr.mpr ⟨hit,mem.emit x f⟩,?_,ev.2.2.2.2.2⟩
  have rdHost := ((q.observers.ordered d).cell x f).read
  have eq := q.source.g.ok.valueAgreement rdHost
  rw [ev.2.2.2.1, ← same] at eq
  exact eq.symm.trans ev.2.2.2.2.1.symm

#assert_proof_axioms observedAt
#assert_proof_axioms loads
#assert_proof_axioms atFinish
#print axioms atFinish
end Q1.Progress.Output.Dispatch.W2.Full
