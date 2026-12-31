import ChainMapping
import ParamLayout
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Safe
open Chain
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

-- One output allocation per reader, two active sources, two channels.
-- A cut may give an empty half. Packets use original token numbers.
def side (cut t : Nat) : D := if t < cut then 0 else 1
def packets (src : Source) (n cut : D → Nat) (c s : D) :=
  (((List.range (n s)).filter fun t =>
    decide (side (cut s) t = c) && Nvl.Pack.mask (src s t) != 0).map
      fun t => (⟨t,Nvl.Pack.mask (src s t)⟩ : Packet))

-- A common source-rank prefix and adjacent *encoded* channel boundaries.
-- Individual queue checks decode these values into actual scatter bases.
def adjacent (p q : Q.Prefix) :=
  p.rankBase 0 = 0 ∧ p.rankBase 1 = Q.Prefix.decode (q.finish 0) ∧
    ∀ s, p.start s = -1 ∧ p.finish s = q.start s ∧ p.rankBase s = q.rankBase s
instance (p q : Q.Prefix) : Decidable (adjacent p q) := by unfold adjacent; infer_instance

structure Plan where
  n : D → Nat
  cut : D → Nat
  src : Source
  lo : Reader → Nat
  experts : Reader → Nat
  pad : D → D → Nat → Row
  chan : D → Channel
  legal : ∀ s t, t < n s → Nvl.Pack.Legal false (src s t)
  streams : ∀ c s, (chan c).p s = packets src n cut c s
  valid : ∀ c, (chan c).Valid
  starts : ∀ r, adjacent ((chan 0).path r).out.record.p ((chan 1).path r).out.record.p

namespace Plan
variable (a : Plan)
abbrev q (c : D) (r : Reader) := (a.chan c).queue r
abbrev pref (c : D) (r : Reader) := ((a.chan c).path r).out.record.p
abbrev input (r : Reader) := sender a.src a.lo a.experts r
def wants (r : Reader) (s : D) (t : Nat) := t < a.n s ∧ a.src s t (1536+r.val) = 1

theorem packet (c s : D) (x : Packet) :
    x ∈ (a.chan c).p s ↔ x.token < a.n s ∧ side (a.cut s) x.token = c ∧
      Nvl.Pack.mask (a.src s x.token) = x.mask ∧ x.mask ≠ 0 := by
  rw [a.streams]
  simp only [packets,List.mem_map,List.mem_filter,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,bne_iff_ne]
  constructor
  · rintro ⟨t,⟨ht,hc,hb⟩,rfl⟩
    exact ⟨ht,hc,rfl,hb⟩
  · rintro ⟨ht,hc,he,hb⟩
    exact ⟨x.token,⟨ht,hc,he.symm ▸ hb⟩,by rw [he]⟩

theorem atIndex (c s : D) (i : (a.chan c).T s) :
    let x := get (a.chan c).p s i
    x.token < a.n s ∧ Nvl.Pack.mask (a.src s x.token) = x.mask := by
  have lt : i.val < ((a.chan c).p s).length := i.isLt
  have mem : get (a.chan c).p s i ∈ (a.chan c).p s := by
    simp [Chain.get,List.getElem?_eq_getElem lt]
  have e := (a.packet c s _).mp mem
  exact ⟨e.1,e.2.2.1⟩

def packed (c : D) : (a.chan c).Packing :=
  Channel.Packing.buildWith (a.valid c) a.src
    (fun s i => a.legal s _ (a.atIndex c s i).1)
    (fun s i => (a.atIndex c s i).2) a.lo a.experts (a.pad c)

theorem selects (c : D) (r : Reader) (s : D) (t : Nat) :
    t ∈ selected (a.chan c).p r s ↔ a.wants r s t ∧ side (a.cut s) t = c := by
  simp only [selected,List.mem_map,List.mem_filter,a.packet]
  constructor
  · rintro ⟨x,⟨⟨lt,hc,hm,_⟩,test⟩,rfl⟩
    rw [← hm] at test
    exact ⟨⟨lt,((Nvl.Pack.flags (a.legal s _ lt)).2 r).mp test⟩,hc⟩
  · rintro ⟨⟨lt,flag⟩,hc⟩
    have hit := ((Nvl.Pack.flags (a.legal s _ lt)).2 r).mpr flag
    have ne : Nvl.Pack.mask (a.src s t) ≠ 0 := by
      intro e
      simp [e] at hit
    exact ⟨⟨t,_⟩,⟨⟨lt,hc,rfl,ne⟩,hit⟩,rfl⟩

theorem check (c : D) (r : Reader) : (a.q c r).Valid :=
  Q.Record.valid ((a.valid c).route r).sample.1

theorem issued (c : D) (r : Reader) (s : D) (t : Nat) :
    (∃ j : (a.q c r).I, (a.q c r).src j=s ∧ (a.q c r).token j=t) ↔
      a.wants r s t ∧ side (a.cut s) t = c := by
  rw [← (a.check c r).route.complete,← ((a.valid c).route r).target]
  exact a.selects c r s t

abbrev Event (r : Reader) := (c : D) × (a.q c r).I
def key {r : Reader} (j : a.Event r) :=
  ((a.q j.1 r).src j.2, (a.q j.1 r).token j.2)
def row {r : Reader} (j : a.Event r) := (a.q j.1 r).row j.2

theorem origin {r : Reader} (j : a.Event r) :
    a.wants r (a.key j).1 (a.key j).2 ∧ side (a.cut (a.key j).1) (a.key j).2 = j.1 :=
  (a.issued _ _ _ _).mp ⟨j.2,rfl,rfl⟩

theorem once (r : Reader) (s : D) (t : Nat) :
    a.wants r s t ↔ ∃ j : a.Event r, a.key j = (s,t) ∧ ∀ k, a.key k = (s,t) → k = j := by
  constructor
  · intro hw
    obtain ⟨j,hs,ht⟩ := (a.issued _ _ _ _).mpr ⟨hw,rfl⟩
    refine ⟨⟨_,j⟩,Prod.ext hs ht,?_⟩
    rintro ⟨c,k⟩ eq
    have hc := (a.origin (r:=r) ⟨c,k⟩).2
    rw [eq] at hc
    change side (a.cut s) t = c at hc
    subst c
    exact congrArg (Sigma.mk _) ((a.check _ r).route.unique k j
      ((congrArg Prod.fst eq).trans hs.symm) (.inl ((congrArg Prod.snd eq).trans ht.symm)))
  · rintro ⟨j,e,_⟩
    simpa only [e] using (a.origin j).1

def base (r : Reader) (s c : D) := (a.q c r).base s
def stop (r : Reader) (s c : D) := a.base r s c + ((a.q c r).targets s).length
def size (r : Reader) := a.stop r 1 1

theorem tiles (r : Reader) :
    a.base r 0 0 = 0 ∧ a.base r 1 0 = a.stop r 0 1 ∧
    ∀ s, a.base r s 1 = a.stop r s 0 := by
  have x : (a.pref 0 r).matchesQ (a.q 0 r) :=
    Q.Record.prefixOK ((a.valid 0).route r).sample.1
  have y : (a.pref 1 r).matchesQ (a.q 1 r) :=
    Q.Record.prefixOK ((a.valid 1).route r).sample.1
  have st : adjacent (a.pref 0 r) (a.pref 1 r) := a.starts r
  have starts (s : D) : a.base r s 0 = (a.pref 0 r).rankBase s := by
    rw [base,← (x s).2.1,Q.Prefix.seed,(st.2.2 s).1]
    rfl
  have ends (c s : D) (v : (a.pref c r).matchesQ (a.q c r)) :
      a.stop r s c = (a.pref c r).rankBase s + Q.Prefix.decode ((a.pref c r).finish s) := by
    rw [stop,base,← (v s).2.1,Q.Prefix.seed,(v s).2.2,Nat.add_assoc]
  refine ⟨(starts 0).trans st.1,?_,?_⟩
  · rw [starts,st.2.1,ends _ _ y,← (st.2.2 0).2.2,st.1,Nat.zero_add]
  · intro s
    rw [ends _ _ x,base,← (y s).2.1,Q.Prefix.seed,(st.2.2 s).2.1,(st.2.2 s).2.2]

theorem inside {r : Reader} (j : a.Event r) :
    a.base r (a.key j).1 j.1 ≤ a.row j ∧ a.row j < a.stop r (a.key j).1 j.1 :=
  ⟨Nat.le_add_right _ _,Nat.add_lt_add_left ((a.check j.1 r).route.bound j.2) _⟩

theorem monoSegment (r : Reader) (s c : D) : a.base r s c ≤ a.stop r s c :=
  Nat.le_add_right _ _

private theorem both (x : D) : x=0 ∨ x=1 := by revert x; decide

theorem range (r : Reader) (n : Nat) :
    n < a.size r ↔ ∃ j : a.Event r, a.row j = n := by
  obtain ⟨e0,e1,e⟩ := a.tiles r
  have x := e 0
  have y := e 1
  have le := a.monoSegment r 0 1
  have lt := a.monoSegment r 1 0
  have hi := a.monoSegment r 1 1
  unfold size
  constructor
  · intro h
    have seg : ∃ s c, a.base r s c ≤ n ∧ n < a.stop r s c := by
      by_cases h0 : n < a.stop r 0 0
      · exact ⟨0,0,by omega⟩
      by_cases h1 : n < a.stop r 0 1
      · exact ⟨0,1,by omega⟩
      by_cases h2 : n < a.stop r 1 0
      · exact ⟨1,0,by omega⟩
      exact ⟨1,1,by omega⟩
    obtain ⟨s,c,hc⟩ := seg
    let b : Q.Segment := ⟨((a.chan c).path r).out,s⟩
    obtain ⟨j,_,eq,_⟩ := (b.addresses ((a.valid c).route r).sample n).mp hc
    exact ⟨⟨c,j⟩,eq⟩
  · rintro ⟨j,rfl⟩
    have v := (a.inside j).2
    rcases both (a.key j).1 with hs|hs <;> rcases both j.1 with hc|hc <;>
      rw [hs,hc] at v <;> omega

-- Source-major, stable token order even when scans interleave arbitrarily.
theorem ordered {r : Reader} (i j : a.Event r)
    (lt : (a.key i).1 < (a.key j).1 ∨
      ((a.key i).1 = (a.key j).1 ∧ (a.key i).2 < (a.key j).2)) :
    a.row i < a.row j := by
  have hi := (a.inside i).2
  have hj := (a.inside j).1
  obtain ⟨_,e1,e⟩ := a.tiles r
  rcases lt with src|⟨hs,ht⟩
  · have x := e 0
    have y := e 1
    have le := a.monoSegment r 0 1
    have ge := a.monoSegment r 1 0
    have pair : ∀ s t : D, s < t → s=0 ∧ t=1 := by decide
    rw [(pair _ _ src).1] at hi
    rw [(pair _ _ src).2] at hj
    rcases both i.1 with ci|ci <;> rcases both j.1 with cj|cj <;>
      rw [ci] at hi <;> rw [cj] at hj <;> omega
  by_cases eq : i.1=j.1
  · obtain ⟨c,k⟩ := i
    obtain ⟨d,l⟩ := j
    change c=d at eq
    subst d
    change (a.q c r).src k = (a.q c r).src l at hs
    change (a.q c r).token k < (a.q c r).token l at ht
    have v := (a.check c r).route
    have idx : k.val < l.val := by
      rcases Nat.lt_trichotomy k.val l.val with h|h|h
      · exact h
      · rw [Fin.ext h] at ht
        exact False.elim (Nat.lt_irrefl _ ht)
      · exact False.elim (Nat.lt_asymm ht (v.ordered l k hs.symm h).2)
    change (a.q c r).row k < (a.q c r).row l
    rw [Route.row,Route.row,hs]
    exact Nat.add_lt_add_left (v.ordered k l hs idx).1 _
  have x := (a.origin i).2
  have y := (a.origin j).2
  rw [hs] at x hi
  unfold side at x y
  have pair : i.1=0 ∧ j.1=1 := by
    split at x <;> split at y
    · exact False.elim (eq (x.symm.trans y))
    · exact ⟨x.symm,y.symm⟩
    · omega
    · exact False.elim (eq (x.symm.trans y))
  rw [pair.1] at hi
  rw [pair.2,e] at hj
  exact Nat.lt_of_lt_of_le hi hj

theorem disjoint {r : Reader} (i j : a.Event r) (eq : a.row i = a.row j) : i=j := by
  have x := mt (a.ordered i j) (Nat.not_lt.mpr (Nat.le_of_eq eq.symm))
  have y := mt (a.ordered j i) (Nat.not_lt.mpr (Nat.le_of_eq eq))
  have hs : (a.key i).1 = (a.key j).1 := by
    apply Fin.ext
    have h := fun h => x (.inl h)
    have g := fun h => y (.inl h)
    change ¬ (a.key i).1.val < (a.key j).1.val at h
    change ¬ (a.key j).1.val < (a.key i).1.val at g
    omega
  have lt : ¬ (a.key i).2 < (a.key j).2 := fun h => x (.inr ⟨hs,h⟩)
  have gt : ¬ (a.key j).2 < (a.key i).2 := fun h => y (.inr ⟨hs.symm,h⟩)
  have same : a.key i = a.key j := Prod.ext hs (by omega)
  obtain ⟨k,_,unique⟩ := (a.once _ _ _).mp (a.origin j).1
  exact (unique i same).trans (unique j rfl).symm
end Plan

structure Execution (a : Plan) where
  run : ∀ c, (a.chan c).Joint (a.valid c) c (a.packed c)

variable {a : Plan}

structure Correct (z : Execution a) : Prop where
  delivery : ∀ r s t, a.wants r s t ↔
    ∃ j : a.Event r, a.key j = (s,t) ∧ ∀ k, a.key k = (s,t) → k = j
  rows : ∀ r n, n < a.size r ↔
    ∃ j : a.Event r, a.row j = n ∧ ∀ k, a.row k = n → k = j
  stable : ∀ r (i j : a.Event r), (a.key i).1 < (a.key j).1 ∨
      ((a.key i).1 = (a.key j).1 ∧ (a.key i).2 < (a.key j).2) → a.row i < a.row j
  rdma : ∀ c r s (i : (a.chan c).T s) b data, (a.chan c).needed r s i b data →
    let g := (z.run c).flow.graph s
    g.x.readsFrom (g.take r data i b) = g.put i b ∧
      g.x.readValue (g.take r data i b) = (a.packed c).value s i b
  safeRDMA : ∀ c r s (i j : (a.chan c).T s), i.val < j.val →
    (a.chan c).slot s i = (a.chan c).slot s j →
      ((a.chan c).rx r s i).inspect < ((a.chan c).tx s j).admit ∧
      (a.src s (Chain.get (a.chan c).p s i).token (1536+r.val) = 1 →
        ∀ b, (z.run c).flow.c.serve r s i b < ((a.chan c).tx s j).admit)
  safeNVL : ∀ c r (i j : (a.q c r).I), i.val < j.val →
    i.val % (a.q c r).capacity = j.val % (a.q c r).capacity →
      ∀ u f, ((z.run c).e r).cause (.load i u) (.put j f)
  safeTile : ∀ c r (i j : (a.q c r).I), i.val < j.val →
    ∀ w, ((z.run c).e r).cause (.pull i w) (.fill j w)
  output : ∀ c r (j : (a.q c r).I), let e := (z.run c).e r
    (∀ l, Q.scatter e (a.pref c r) j l = a.row (r:=r) ⟨c,j⟩) ∧
    (∀ u, e.readsFrom (.load j u) = .put j u.field) ∧
    (∀ w, e.readsFrom (.pull j w) = .fill j w) ∧
    (∀ f, e.readsFrom (.fetch j f) = .emit j f ∧
      e.readValue (.fetch j f) = Q.spec (a.input r) ((a.q c r).src j) ((a.q c r).token j) f)

theorem safety (z : Execution a) : Correct z := by
  have runs := fun c r => (Q.Tma.Edges.localRun
    (((z.run c).flow.reduce (a.valid c) r _ _).mp ((z.run c).ready r))).run
      ((a.valid c).route r).sample.2.2
  refine ⟨a.once,?_,fun _ => a.ordered,?_,?_,?_,?_,?_⟩
  · intro r n
    rw [a.range]
    exact ⟨fun ⟨j,h⟩ => ⟨j,h,fun k e => a.disjoint k j (e.trans h.symm)⟩,
      fun ⟨j,h,_⟩ => ⟨j,h⟩⟩
  · intro c r s i b data act
    let g := (z.run c).flow
    exact (g.look s).source (g.land s) (a.valid c) r (g.timed r) data i b act
  · intro c r s i j lt eq
    have reuse := ((z.run c).path r s i).2.2 j lt eq
    refine ⟨reuse.1,fun hit => reuse.2 ?_⟩
    rw [(z.run c).flow.mask (a.valid c),← (a.atIndex c s i).2]
    exact ((Nvl.Pack.flags (a.legal s _ (a.atIndex c s i).1)).2 r).mpr hit
  · exact fun c r i j lt eq u f => (runs c r).reverse i j u f lt eq
  · exact fun c r i j lt w => (runs c r).retire i j w lt
  · intro c r j
    let x := runs c r
    refine ⟨x.shuffle (Q.Record.prefixOK ((a.valid c).route r).sample.1) j,
      x.slot j,x.tile j,fun f => ⟨x.output j f,?_⟩⟩
    rw [x.consume ((a.packed c).legal r)]
    cases f <;> rfl

theorem realizable (a : Plan) (space : ∀ c r, (a.chan c).spacing r)
    (prior : D → D → Nat → Nat) (init : D → Reader → Q.Cell → Nat) :
    ∃ z : Execution a, Correct z ∧ ∀ c,
      (z.run c).flow = Channel.Flow.witness (a.valid c) c (a.packed c) (space c) (prior c) ∧
      ∀ r, ((z.run c).v r).initial = init c r := by
  have choices := fun c => Channel.Joint.existsFor (a.valid c) c (a.packed c)
    (space c) (prior c) (init c)
  let z : Execution a := ⟨fun c => Classical.choose (choices c)⟩
  refine ⟨z,safety z,fun c => ?_⟩
  have h := Classical.choose_spec (choices c)
  exact ⟨h.1,h.2.1⟩

#assert_proof_axioms Plan.selects
#assert_proof_axioms Plan.tiles
#assert_proof_axioms safety
#assert_proof_axioms realizable
end CommVerify.DeepEP.Normal.Safe
