import ParamProgram
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal
open CommVerify.EventGraph

namespace Q
variable {q : Q} {h : q.Valid} {d : Input} {v : Values q} {e : q.Ex}
namespace Run
variable (r : Run d h v e)
include r

omit r in
private theorem chain {P : q.I → Prop} (i j : q.I) (lt : i.val < j.val)
    (start : ∀ k : q.I, i.val+1 = k.val → P k)
    (next : ∀ k m : q.I, k.val+1=m.val → P k → P m) : P j := by
  obtain ⟨a,ha⟩ := j
  induction a with
  | zero => simp at lt
  | succ a ih =>
    change i.val < a+1 at lt
    by_cases eq : i.val = a
    · exact start _ (by simp [eq])
    · exact next ⟨a,by omega⟩ _ rfl (ih (by omega) (by simp;omega))

theorem retire (i j : q.I) (w : XWord) (lt : i.val < j.val) :
    e.cause (.pull i w) (.fill j w) :=
  chain (P:=fun k => e.cause (.pull i w) (.fill k w)) i j lt
    (fun _ => r.retireNext i _ w)
    (fun k m he hp => r.ok.causeTrans hp (r.ok.causeTrans (r.ready k w) (r.retireNext k m w he)))

theorem depart (i : q.I) (u : Use) : e.cause (.load i u) (.pay (h.endpoint i)) := by
  obtain ⟨lo,hi,_⟩ := h.partition i
  let j : q.I := ⟨q.batch i-1,by omega⟩
  have fin : j.val+1 = q.batch i := Nat.sub_add_cancel (by omega)
  have eq : q.batch j = q.batch i := h.inside i j.val (by omega) (by omega)
  have last := r.last j u (fin.trans eq.symm)
  rw [show h.endpoint j = h.endpoint i from Subtype.ext eq] at last
  by_cases same : i.val = j.val
  · rw [Fin.ext same] at last ⊢;exact last
  exact r.ok.causeTrans (chain (P:=fun k => e.cause (.load i u) (.load k u)) i j (by omega)
    (fun _ => r.step i _ u) (fun k m he hp => r.ok.causeTrans hp (r.step k m u he))) last

theorem observed (a : q.End) :
    ∃ k, e.readsFrom (.see a) = .post k ∧ q.top k = a.val := by
  have wr := r.ok.rfIsWrite (r:=.see a) rfl
  have ad := r.ok.rfSameAddress (r:=.see a) rfl
  have eq := (r.ok.valueAgreement (r:=.see a) rfl).symm.trans (r.seen a)
  cases hw : e.readsFrom (.see a) with
  | prior c =>
    rw [hw] at ad eq
    change c = .tail at ad
    subst c
    exact False.elim ((Nat.ne_of_gt a.property.1) eq.symm)
  | post k => rw [hw] at eq;exact ⟨k,rfl,eq⟩
  | _ => rw [hw] at ad wr;simp [program,addr,access] at ad wr

theorem forward (j : q.I) (u : Use) (f : F) : e.cause (.put j f) (.load j u) := by
  obtain ⟨k,hk,eq⟩ := r.observed (h.endpoint j)
  have s : e.cause (.post k) (.see (h.endpoint j)) := by
    rw [← hk]
    refine r.ok.directSyncCausal (r:=.see (h.endpoint j)) rfl ?_ trivial trivial
    rw [hk];exact True.intro
  exact r.ok.causeTrans (r.publish j k f (eq.symm ▸ (h.partition j).1 : j.val < q.top k))
    (r.ok.causeTrans s (r.inbound j u))

theorem granted (k : q.Wrap) :
    ∃ a : q.End, e.readsFrom (.poll k) = .pay a ∧ a.val ≤ k.val.val ∧ k.val.val < a.val+q.capacity := by
  have wr := r.ok.rfIsWrite (r:=.poll k) rfl
  have ad := r.ok.rfSameAddress (r:=.poll k) rfl
  obtain ⟨lo,hi⟩ := r.room k
  rw [r.ok.valueAgreement (r:=.poll k) rfl] at lo hi
  cases hw : e.readsFrom (.poll k) with
  | prior c =>
    rw [hw] at ad hi
    change c = .head at ad
    subst c
    change k.val.val < 0+q.capacity at hi
    have := k.property
    omega
  | pay a => rw [hw] at lo hi;exact ⟨a,rfl,lo,hi⟩
  | _ => rw [hw] at ad wr;simp [program,addr,access] at ad wr

theorem reverse (i j : q.I) (u : Use) (f : F) (lt : i.val < j.val)
    (same : i.val % q.capacity = j.val % q.capacity) : e.cause (.load i u) (.put j f) := by
  have dist := distance h.positive lt same
  let k : q.Wrap := ⟨j,by omega⟩
  obtain ⟨a,src,lo,hi⟩ := r.granted k
  change a.val ≤ j.val at lo
  change j.val < a.val+q.capacity at hi
  have alive := Nat.lt_of_le_of_lt lo j.isLt
  have s : e.cause (.pay a) (.poll k) := by
    rw [← src]
    refine r.ok.directSyncCausal (r:=.poll k) rfl ?_ trivial trivial
    rw [src];exact alive
  have le : (h.endpoint i).val ≤ a.val := h.before a (by omega)
  have prior : e.cause (.load i u) (.pay a) := by
    rcases Nat.lt_or_eq_of_le le with l|eq
    · exact r.ok.causeTrans (r.depart i u) (r.ok.programOrderCausal l)
    · rw [← Subtype.ext eq];exact r.depart i u
  exact r.ok.causeTrans prior (r.ok.causeTrans s (r.reserve k f))

theorem slot (j : q.I) (u : Use) : e.readsFrom (.load j u) = .put j u.field := by
  apply r.ok.readsFromUnique rfl (r.forward j u _)
  intro w wr ad
  cases w with
  | prior c => exact .inr (.inl (r.ok.initializationCoherent wr rfl ad trivial (fun h => h)))
  | put i f =>
    simp [program,addr] at ad
    obtain ⟨same,rfl⟩ := ad
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · exact .inr (.inl (r.ok.causalWritesCoherent wr rfl (by simp [program,addr,same])
        (r.ok.causeTrans (r.forward i u _) (r.reverse i j u _ lt same))))
    · exact .inl (by rw [Fin.ext eq])
    · exact .inr (.inr (r.reverse j i u _ gt same.symm))
  | _ => simp [program,addr,access] at ad wr

theorem tile (j : q.I) (w : XWord) : e.readsFrom (.pull j w) = .fill j w := by
  apply r.ok.readsFromUnique rfl (r.ready j w)
  intro a wr ad
  cases a with
  | prior c => exact .inr (.inl (r.ok.initializationCoherent wr rfl ad trivial (fun h => h)))
  | fill i x =>
    simp [program,addr] at ad
    subst x
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · exact .inr (.inl (r.ok.causalWritesCoherent wr rfl rfl
        (r.ok.causeTrans (r.ready i w) (r.retire i j w lt))))
    · exact .inl (by rw [Fin.ext eq])
    · exact .inr (.inr (r.retire j i w gt))
  | _ => simp [program,addr,access] at ad wr

theorem output (j : q.I) (f : F) : e.readsFrom (.fetch j f) = .emit j f := by
  apply r.ok.readsFromUnique rfl (r.deliver j f)
  intro w wr ad
  cases w with
  | prior c => exact .inr (.inl (r.ok.initializationCoherent wr rfl ad trivial (fun h => h)))
  | emit i g =>
    simp [program,addr] at ad
    exact .inl (by rw [h.route.disjoint i j ad.1,ad.2])
  | _ => simp [program,addr,access] at ad wr

theorem current (j : q.I) (u : Use) : e.readValue (.load j u) = wire d q j u.field := by
  rw [r.ok.valueAgreement (r:=.load j u) rfl,r.slot];rfl

theorem consume (hd : legal d q) (j : q.I) (f : F) : e.readValue (.fetch j f) = answer d q j f := by
  rw [r.ok.valueAgreement (r:=.fetch j f) rfl,r.output]
  change v.result j f = _
  have x (w) : e.readValue (.pull j w) = wire d q j (.x w) := by
    rw [r.ok.valueAgreement (r:=.pull j w) rfl,r.tile]
    exact (r.staged j w).trans (r.current j (.x w))
  rw [r.result]
  simp only [x,r.current,compute_ok d hd j]

end Run
#assert_proof_axioms Run.consume
#assert_proof_axioms Run.reverse
end Q
end CommVerify.DeepEP.Normal
