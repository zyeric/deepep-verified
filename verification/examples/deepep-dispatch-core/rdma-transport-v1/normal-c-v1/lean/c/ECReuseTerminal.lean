import ECReuseCompatibility

/-! Exact terminal domain of the strengthened logical landing program.
A prefix may exclude packets with no readers yet. In a cold complete
trace every reserved packet has a real selected consumer for all words.
The only additional control hypotheses below are cold start and Done. -/
namespace EveningC.Reuse.Projection
open Q1.Progress Q1.Progress.Output
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program)

variable {B : Launch} {v : Pair.Trace B} {c d : D} {s : S} {q n : Nat} {f : F}
  {a : Direct.Bytes B d} {X : Execution Op Nat}

/-- At any cut, a consumed representative has read every word by copy. -/
theorem representedUsed (cold : v.state 0 = Pair.initial B)
    (h : Represented v d n c s q) (f : F) : Used v d n c s q f := by
  obtain ⟨x,ch,src,id⟩ := h
  have act : Access (v.channel x.item.point.channel) d x.item.source x.r
      x.item.ticket .copy x.item.clock := .copy x.actual.action.event
  rw [ch,src,id] at act
  exact ⟨x.r,.copy,x.item.clock,act,rowClock cold x,.inl rfl⟩

theorem usedPack (cold : v.state 0 = Pair.initial B) (h : Used v d n c s q f) :
    HasPack v d n c s q := by
  obtain ⟨_,_,_,act,inside,field⟩ := h
  obtain ⟨t,p,pack,_⟩ := act.reservation cold field.request inside
  exact ⟨t,p,pack⟩

/-- Every terminal ticket, not just tickets at aliased consumed cells. -/
theorem terminalDomain (cold : v.state 0 = Pair.initial B) (done : Done v n) :
    HasPack v d n c s q ↔ Represented v d n c s q := by
  constructor
  · rintro ⟨_,_,pack⟩
    exact represented cold done pack.member pack.ticket
  · intro rep
    exact usedPack cold (representedUsed cold rep .mask)

theorem terminalField (cold : v.state 0 = Pair.initial B) (done : Done v n) (f : F) :
    Used v d n c s q f ↔ HasPack v d n c s q :=
  ⟨usedPack cold,fun pack => representedUsed cold ((terminalDomain cold done).mp pack) f⟩

theorem terminalStore (cold : v.state 0 = Pair.initial B) (done : Done v n) (f : F) :
    mode v d n (.put c s q f) = .write ↔
      ∃ x : Direct.Row v d n, (mapping v d n).writer x (.rdma f) = .put c s q f := by
  constructor
  · intro active
    rw [mode] at active
    split at active
    · rename_i used
      obtain ⟨x,ch,src,id⟩ := (terminalDomain cold done).mp (usedPack cold used)
      refine ⟨x,?_⟩
      change Op.put x.item.point.channel x.item.source x.item.ticket f = _
      rw [ch,src,id]
    · contradiction
  · rintro ⟨x,eq⟩
    change Op.put x.item.point.channel x.item.source x.item.ticket f = .put c s q f at eq
    obtain ⟨ch,src,id,_⟩ := Op.put.inj eq
    exact writes (representedUsed cold ⟨x,ch,src,id⟩ f)

/-- This witnesses RF and the actual source word for each active write
of the terminal projection, in any consistent execution of this program. -/
theorem terminalRead (cold : v.state 0 = Pair.initial B) (done : Done v n)
    (ok : Consistent (program (schedule v n a)) X) (pack : HasPack v d n c s q) (f : F) :
    ∃ x : Direct.Row v d n, (mapping v d n).writer x (.rdma f) = .put c s q f ∧
      X.readsFrom ((mapping v d n).read x (.rdma f)) = .put c s q f ∧
      X.readValue ((mapping v d n).read x (.rdma f)) = a.wire x f := by
  have used := (terminalField cold done f).mpr pack
  obtain ⟨x,eq⟩ := (terminalStore cold done f).mp (writes used)
  have id : Native.Joint.Token B x.item.point.channel d x.item.source x.item.token x.item.ticket :=
    Native.Joint.token x.actual.member x.actual.locate
  have act : Access (v.channel x.item.point.channel) d x.item.source x.r
      x.item.ticket .copy x.item.clock := .copy x.actual.action.event
  exact ⟨x,eq,(aligned cold ok x f).trans eq,
    (handover cold n a X).word (layout cold n a) cold ok (data v n a) act
      (rowClock cold x) (f := f) (.inl rfl) id⟩

#assert_proof_axioms representedUsed
#assert_proof_axioms usedPack
#assert_proof_axioms terminalDomain
#assert_proof_axioms terminalField
#assert_proof_axioms terminalStore
#assert_proof_axioms terminalRead
#print axioms terminalField
#print axioms terminalRead
end EveningC.Reuse.Projection
