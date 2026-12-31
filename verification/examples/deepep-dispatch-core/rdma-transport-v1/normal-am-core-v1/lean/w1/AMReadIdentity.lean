import AMPort

/-! Repeated observations of a shared field can use the same writer.
The logical and canonical source reads retain the full use. The host
output case additionally uses separation of reached output cells. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel.Port
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}

private theorem visitSame (x y : Visit v d n) (row : x.row = y.row) : x = y := by
  obtain ⟨a,i,l⟩ := x
  obtain ⟨b,j,r⟩ := y
  change a = b at row
  subst b
  have clock := l.unique r
  subst j
  rfl

private abbrev ReadId := D × D × R × Nat × Layer

private def identityOf (a : Port v n) : ReadId :=
  (a.d,a.visit.row.item.point.channel,a.visit.row.r,a.visit.row.item.clock,a.layer)

private theorem sameId (a b : Port v n) (eq : identityOf a = identityOf b) : a = b := by
  obtain ⟨d,x,l⟩ := a
  obtain ⟨d',y,k⟩ := b
  simp only [identityOf,Prod.mk.injEq] at eq
  obtain ⟨dd,ch,r,cp,layer⟩ := eq
  subst d'
  subst k
  have index := x.row.actual.action.index
  rw [ch,r,cp] at index
  have same := visitSame x y (Direct.sameEntry ch r (index.symm.trans y.row.actual.action.index))
  subst y
  rfl

private def logicalId (p : Posting v) : Event p → Option ReadId
  | .inl (d,.get c _ r _ .copy i f) => some (d,c,r,i,.data (.rdma f))
  | .inr (.inl (.inr (i,f))) => some (i.d,i.item.point.channel,i.r,i.start,.work f)
  | .inr (.inr (.inl (.inr (e,t)))) =>
    some (e.issue.d,e.issue.item.point.channel,e.issue.r,e.issue.start,.data (.slot t))
  | .inr (.inr (.inr (.inl (.inr (e,w))))) =>
    some (e.issue.d,e.issue.item.point.channel,e.issue.r,e.issue.start,.data (.tile w))
  | .inr (.inr (.inr (.inr (.inr (e,f))))) =>
    some (e.issue.d,e.issue.item.point.channel,e.issue.r,e.issue.start,.data (.output f))
  | _ => none

private theorem logicalTag (a : Port v n) (p : Posting v) :
    logicalId p (a.rd p) = some (identityOf a) := by
  obtain ⟨_,_,t|_⟩ := a
  · cases t <;> rfl
  rfl

theorem rd_iff (a b : Port v n) (p : Posting v) : a.rd p = b.rd p ↔ a = b := by
  refine ⟨?_,congrArg (fun x : Port v n => x.rd p)⟩
  intro eq
  exact sameId a b (Option.some.inj ((logicalTag a p).symm.trans
    ((congrArg (logicalId p) eq).trans (logicalTag b p))))

private theorem outputSame (a b : Port v n) (same : a.name = b.name)
    (host : ∃ f : F, a.layer = .data (.output f)) : a = b := by
  have dest := a.owner.symm.trans ((congrArg Key.dest same).trans b.owner)
  obtain ⟨d,x,l⟩ := a
  obtain ⟨d',y,k⟩ := b
  change d = d' at dest
  subst d'
  obtain ⟨f,out⟩ := host
  change l = .data (.output f) at out
  subst l
  cases k with
  | work => contradiction
  | data t =>
    cases t with
    | output g =>
      change Channel.Key.output d x.row.r (x.row.item.row B d x.row.r) f =
        Channel.Key.output d y.row.r (y.row.item.row B d y.row.r) g at same
      have field : f = g := (Channel.Key.output.inj same).2.2.2
      subst g
      have hit := Channel.Key.output.inj same
      have loc : Direct.cell x.row (.output f) = Direct.cell y.row (.output f) := by
        simp only [Direct.cell,Direct.Cell.output.injEq]
        exact ⟨hit.2.1,hit.2.2.1,True.intro⟩
      have eq := visitSame x y (Direct.rowUnique f loc)
      subst y
      rfl
    | _ => contradiction

private theorem sameReadName {u : DLayout.SharedInput B} {s : Source v n u}
    (a b : Port v n) (sep : Separates s) (eq : a.read s = b.read s) : a.name = b.name := by
  have first := a.physical s
  have second := b.physical s
  have writers := congrArg s.g.x.readsFrom eq
  rw [first.1.source,second.1.source] at writers
  apply sep a.name b.name a.reached b.reached
  rw [← first.2,← second.2,writers]

section SourceTags
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "z0" => W2.Rise.model u fit h done

private def sourceId : (z0).source.g.E → Option ReadId
  | ⟨true,.old d (.get x t)⟩ => some (d,x.item.point.channel,x.r,x.item.clock,.data t)
  | ⟨true,.pull d x f⟩ => some (d,x.item.point.channel,x.r,x.item.clock,.work f)
  | _ => none

private theorem sourceTag (a : Port v n) :
    sourceId u fit h done (a.read (z0).source) = some (identityOf a) ∨
      ∃ f : F, a.layer = .data (.output f) := by
  obtain ⟨_,_,t|_⟩ := a
  · cases t with
    | output f => exact .inr ⟨f,rfl⟩
    | _ => exact .inl rfl
  exact .inl rfl
end SourceTags

theorem read_iff (a b : Port v n) (u : DLayout.SharedInput B)
    (fit : ∀ d, Output.Evening.Fits B d) (h : Provider v n) (done : v.Finished n) :
    a.read (W2.Rise.model u fit h done).source = b.read (W2.Rise.model u fit h done).source ↔
      a = b := by
  refine ⟨?_,congrArg (fun x : Port v n => x.read (W2.Rise.model u fit h done).source)⟩
  intro eq
  have names := sameReadName a b (canonicalSep u fit h done) eq
  rcases sourceTag u fit h done a with left|out
  · rcases sourceTag u fit h done b with right|out
    · exact sameId a b (Option.some.inj (left.symm.trans
        ((congrArg (sourceId u fit h done) eq).trans right)))
    exact (outputSame b a names.symm out).symm
  exact outputSame a b names out

#assert_proof_axioms rd_iff
#assert_proof_axioms read_iff
#print axioms rd_iff
#print axioms read_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel.Port
