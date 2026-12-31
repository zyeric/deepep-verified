import ActiveClock
set_option maxRecDepth 4096
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled Image

namespace Four
variable (x : Body) (e : A → Nat)

theorem ok : Consistent (prog x e) (exec x e) where
  rfIsWrite h := (legal h).1
  rfSameAddress h := (legal h).2.1
  valueAgreement _ := rfl
  programOrderCausal h := h.2
  directSyncCausal h _ _ _ := (legal h).2.2
  causeTrans := Nat.lt_trans
  causeIrrefl _ := Nat.lt_irrefl _
  coherenceTyped h := ⟨h.1,h.2.1,h.2.2.1⟩
  coherenceTrans a b := ⟨a.1,b.2.1,a.2.2.1.trans b.2.2.1,Nat.lt_trans a.2.2.2 b.2.2.2⟩
  coherenceIrrefl _ h := Nat.lt_irrefl _ h.2.2.2
  coherenceTotal := by
    intro u v a b eq ne
    rcases Nat.lt_trichotomy (time u) (time v) with lt|same|lt
    · exact .inl ⟨a,b,eq,lt⟩
    · exact False.elim (ne (inject a b eq same))
    · exact .inr ⟨b,a,eq.symm,lt⟩
  causalWritesCoherent a b eq h := ⟨a,b,eq,h⟩
  initializationCoherent := by
    intro u v w wr eq init other
    refine ⟨w,wr,eq,?_⟩
    have at0 : time u = 0 := by cases u <;> first | rfl | contradiction
    rw [at0]
    rcases writes (x:=x) (baseWr wr) with ⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩
    · exact False.elim (other trivial)
    all_goals simp [time,stamp] <;> (repeat' split) <;> omega
  noCommunicationCycle := by
    intro u v ab comm
    cases comm with
    | readsFrom rd => exact Nat.lt_asymm ab (legal rd).2.2
    | fromRead rd co => exact Nat.lt_asymm ab (later rd co.2.1 co.2.2.1 co.2.2.2)

def arena : Arena (prog x e) where
  loc := id
  separate _ _ _ _ _ _ eq := eq
  write := Example.emit
  writers := by
    intro w wr
    rcases writes (x:=x) (baseWr wr) with ⟨_,rfl⟩|⟨j,c,h,rfl⟩|⟨i,h,rfl⟩|⟨i,h,rfl⟩
    · exact .inl trivial
    · exact .inr (.inr ⟨put j c,h,rfl,rfl⟩)
    · exact .inr (.inr ⟨post i,h,rfl,rfl⟩)
    · exact .inr (.inr ⟨pay i,h,rfl,rfl⟩)
  cleared := by
    intro w _ init eq
    cases w <;> try contradiction
    exact ite_eq_left eq
  issued j h c := ⟨show kind (.put j c) = .write by simp [kind,access,h],id,rfl⟩

def view : Decode (arena x e) where
  effect j s i := if s.op = 5 then .put j ⟨i%396,by omega⟩
    else .read j (Example.inverse (eventWord s i) (s.tid%32))
  hit := by
    intro j h s hit i live
    rw [template.1] at hit
    obtain ⟨v,rfl,rfl⟩ := reverse hit live
    have op : (issue v).op ≠ 5 := by cases v <;> simp [issue,bulkLD,idLD,wtLD,metaLD]
    have vv := forward v
    simp only [op,ite_false,vv.2.2.1,vv.2.2.2.1,Example.recover]
    refine ⟨show kind (.read j v) = .read by simp [kind,access,h],?_⟩
    change data j v.col = _
    simp only [arena,id,data,offset]
    congr 1
    have eq := vv.2.2.2.2
    omega
  issued := by
    intro j _ c
    change E.put j _ = E.put j c
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt c.isLt

theorem load (j : Nat) (v : Use) : (view x e).load j v = .read j v := by
  have op : (issue v).op ≠ 5 := by cases v <;> simp [issue,bulkLD,idLD,wtLD,metaLD]
  simp [Decode.load,view,op,(forward v).2.2.1,(forward v).2.2.2.1,Example.recover]

theorem complete : (view x e).Complete := by
  intro u rd j c addr
  obtain ⟨i,v,hi,_,_,rfl⟩ := onlyReads (x:=x) (baseRd rd) (j:=j) (c:=c) addr
  exact ⟨i,hi,((view x e).iffLoad _ _).mpr ⟨v,(load x e i v).symm⟩⟩

#assert_proof_axioms ok
#assert_proof_axioms complete
end Four
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
