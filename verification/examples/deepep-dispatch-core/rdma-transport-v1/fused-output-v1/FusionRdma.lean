import FusionTransit
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Plan
variable (t : Plan)

def peek (s : Fin 2) (r : Peer) (q : Nat) :=
  let v := t.visit s r (q/2)
  Ev.read (.pub s) v.offer v.observe r.val

def probe (s : Fin 2) (r : Peer) (q : Nat) (i : Fin 2) :=
  Ev.read (.wire s (Use.header 0 i).col) q (t.inspectTime s r q) r.val

def scanAt (s : Fin 2) (r : Peer) (k : Nat) :=
  let v := t.visit s r k
  if v.sampled = 0 then Ev.read (.retired r) 0 v.scan s.val
  else Ev.read (.report s r) (v.sampled-1) v.scan s.val

def admitAt (s : Fin 2) (q : Nat) :=
  Ev.read (.back s) (q/2-2) (t.host s q-5) (q%7)

noncomputable def upstream (slots : List Nat) (s : Fin 2) : Tail 64 (t.program slots) where
  cell := (.pub s,0)
  signal := Ev.write (.pub s)
  poll := t.peek s
  small := by decide
  writers := by
    intro w wr addr
    rcases t.written wr with ⟨_,_,rfl,_⟩|⟨b,i,rfl,bound⟩
    · cases addr
    have eq : b = .pub s := congrArg Prod.fst addr
    subst b
    change i < 32 at bound
    exact .inr ⟨i,by omega,rfl,show 2*i+2 = min (2*i+2) 64 by omega⟩
  published _ _ := trivial
  serial i j lt b := .sender s i j lt (by omega)
  read r q bound := ⟨t.typed (.visible s r (q/2) (by omega)),rfl,trivial⟩
  scope := by intros;trivial

end Plan
namespace Plan.Valid
variable {t : Plan} {d : LedgerData} {rs : List Row} (h : t.Valid d rs)
include h

theorem acquired (slots : List Nat) (s : Fin 2) (r : Peer) (q : Nat) (hq : q < 64) :
    let v := t.visit s r (q/2)
    (t.run slots).cause (.write (.pub s) (q/2)) (t.peek s r q) ∧
    (t.run slots).readValue (t.peek s r q) = 2*v.offer+2 ∧ q < 2*v.offer+2 := by
  have b : t.boundary d s r (q/2) := (h.visits s r).2 ⟨q/2,by omega⟩
  have lo := b.1
  have hi := b.2.2.1
  refine ⟨(t.upstream slots s).ordered (h.consistent slots) r q hq ?_,rfl,by omega⟩
  change q < (2*(t.visit s r (q/2)).offer+2)%4294967296
  omega

-- A repeated offer does not imply another tail poll. Bind the
-- untruncated value to the read used for both hits in this period.
theorem offeredAt (slots : List Nat) (given : Supplied d) (j : Nat) (hj : j < 128) :
    (t.run slots).readValue (t.peek (t.owner j) 7 (t.q j)) =
      Device.offered (Device.route d.bs0 d.bs1 (t.owner j) 7) (t.q j) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,actual,_⟩ := h.atJ j hj
  exact (given.offerAt (j/2) _ _ _ actual).symm

theorem scanned (slots : List Nat) (s : Fin 2) (r : Peer) (k : Nat) (hk : k < 32) :
    let v := t.visit s r k
    (t.program slots).access (t.scanAt s r k) = .read ∧
    (t.run slots).readsFrom (t.scanAt s r k) =
      (if v.sampled = 0 then .write (.retired r) 0 else .write (.report s r) (v.sampled-1)) ∧
    t.stamp (t.scanAt s r k) = v.scan ∧
    (t.run slots).cause (t.scanAt s r k) (.write (.back s) k) := by
  obtain ⟨_,_,before,_⟩ := h.scanFacts s r k hk
  dsimp only [scanAt]
  split
  · exact ⟨t.typed (.readRetired _ _ _ hk (by assumption)),rfl,rfl,before⟩
  · exact ⟨t.typed (.readReport _ _ _ hk (by assumption)),rfl,rfl,before⟩

theorem lastRead (slots : List Nat) (s : Fin 2) (r : Peer) (i : Nat) (hi : i < 64)
    (u : Ev) (use : (∃ p, u = t.probe s r i p) ∨ (r = 7 ∧ ∃ c, u = t.fetch s i c)) :
    t.access u = .read ∧ t.stamp u < (t.visit s r (i/2)).report ∧
      (t.run slots).cause (t.peek s r i) u := by
  obtain ⟨_,_,start,endAt,_⟩ := h.priorToScan s i hi r
  rcases use with ⟨p,rfl⟩|⟨rfl,c,rfl⟩
  · refine ⟨t.typed (.inspect s r i p hi),?_⟩
    change t.inspectTime s r i < _ ∧ (t.visit s r (i/2)).observe < t.inspectTime s r i
    simp only [inspectTime];split <;> first | omega | split <;> omega
  · have a : t.origin d s (i/2) := h.sides s ⟨i/2,by omega⟩
    have send := a.2.2.2.2.2.1
    refine ⟨t.typed (.fetch _ _ _ hi),?_⟩
    change t.f (t.pos s i)+12 < _ ∧ (t.visit s 7 (i/2)).observe < t.f (t.pos s i)+12
    unfold f
    rw [show t.pos s i/2 = (t.wire s (i/2)).place by unfold pos;omega,send]
    omega

theorem protectWire (slots : List Nat) (s : Fin 2) (r : Peer) (i j : Nat)
    (lt : i < j) (same : i%4 = j%4) (hj : j < 64) (c : Col)
    (u : Ev) (use : (∃ p, u = t.probe s r i p) ∨ (r = 7 ∧ ∃ a, u = t.fetch s i a)) :
    let X := t.run slots
    let poll := t.admitAt s j
    let read := t.scanAt s r (i/2)
    let credit := Ev.write (.back s) (j/2-2)
    X.cause u read ∧ X.cause read credit ∧ X.cause credit poll ∧ X.readsFrom poll = credit ∧
    X.readValue poll = 2*(j/2)-2 ∧ X.cause poll (.write (.wire s c) j) := by
  obtain ⟨_,done,_⟩ := h.lastRead slots s r i (by omega) u use
  obtain ⟨_,_,eq,_⟩ := h.scanned slots s r (i/2) (by omega)
  obtain ⟨scan,ack,later⟩ := h.reuseAfter s r lt same hj
  refine ⟨Nat.lt_trans done (eq.symm ▸ scan),?_,?_,rfl,?_,?_⟩
  · change t.stamp (t.scanAt s r (i/2)) < t.head s (j/2-2)
    rw [eq];exact ack
  · change t.head s (j/2-2) < t.host s j-5;omega
  · change 2*(j/2-2)+2 = _;omega
  · change t.host s j-5 < t.host s j+13;omega

#assert_proof_axioms acquired
#assert_proof_axioms offeredAt
#assert_proof_axioms scanned
#assert_proof_axioms protectWire
end Plan.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
