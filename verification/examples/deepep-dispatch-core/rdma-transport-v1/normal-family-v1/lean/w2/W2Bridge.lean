import W2Observation
import W2Completed

/-! Compare fields, without identifying the event carriers or claiming
a physical time for the host. The stream exists independently of q.
Only this comparison asks for a completed supplied endpoint. -/
namespace W2.Stream
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal (F Use XWord)
open CommVerify.EventGraph (Execution Consistent)
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {d : D}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
    (q : Entrance.Supplied u fit h done) {p : Posting v}
    {X : Execution (Event p) Nat}

def issuedRow (x : Direct.Row v d n) : Issue v :=
  ⟨d,x.r,x.item,x.actual.member,x.actual.locate,x.actual.action⟩
def endedRow (x : Direct.Row v d n) {t : Clocks} (l : EveningC.At x t) : Ended v :=
  ⟨issuedRow x,t,⟨n,l⟩⟩

variable (ok : Consistent (prefixAt u.bytes h.cold p k) X)
include ok

theorem copyAgreement (x : Direct.Row v d n) (early : x.item.clock < k) (f : F) :
    X.readsFrom (pull p (issuedRow x) f) = fill p (issuedRow x) f ∧
    q.source.g.x.readsFrom (q.source.read d x f) = q.source.write d x f ∧
    X.readValue (pull p (issuedRow x) f) = q.source.g.x.readValue (q.source.read d x f) ∧
    X.readValue (load p (issuedRow x) f) =
      q.source.g.x.readValue ((q.source.m d).read x (.rdma f)) := by
  have b := (input ok (issuedRow x) early f)
  have ref := (q.source.provider d).capture x f
  have rd := ((q.source.provider d).binding.prefix x).values.rdma f
  exact ⟨b.2.1.source,ref.1,b.2.1.loaded.trans ref.2.symm,b.1.loaded.trans rd.symm⟩

theorem finishAgreement (x : Direct.Row v d n) {t : Clocks} (l : EveningC.At x t)
    (early : t.finish < k) (op : Use) (w : XWord) (f : F) :
    let e := endedRow x l
    let z := q.placed.view (Entrance.rings u h done fit)
    let sample := DHost.sample (q.observers.host d) x f
    X.readValue (take p e op) = q.source.g.x.readValue ((q.source.m d).read x (.slot op)) ∧
    X.readValue (stage p e w) = q.source.g.x.readValue ((q.source.m d).read x (.tile w)) ∧
    X.readsFrom (fetch p e f) = emit p e f ∧
    q.source.g.x.readsFrom sample = (Stack.output z d).writer x (.output f) ∧
    X.readValue (fetch p e f) = q.source.g.x.readValue sample ∧
    X.readValue (fetch p e f) = (u.bytes d).value x f := by
  have b := observed ok (endedRow x l) early op w f
  have ref := ((q.source.provider d).binding.prefix x).values
  have out := (q.checked.1.same d x f).2.2.1
  have eq : X.readValue (fetch p (endedRow x l) f) = (u.bytes d).value x f :=
    b.2.2.loaded.trans (congrFun (result x l u.bytes) f)
  exact ⟨b.1.loaded.trans (ref.slot op).symm,b.2.1.loaded.trans (ref.tile w).symm,
    b.2.2.source,out.source,eq.trans out.value.symm,eq⟩

#assert_proof_axioms copyAgreement
#assert_proof_axioms finishAgreement
#print axioms finishAgreement
end W2.Stream
