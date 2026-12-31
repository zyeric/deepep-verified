import AMFieldOrder

/-! For a requested output field, give the actual copy, post, consumer
and output observations along each selected input route. The X route
also traverses the matching tile. Compute locality permits arbitrary
values off the declared operand support. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Consistent Execution Program)
open CommVerify.DeepEP.Normal (Use F XWord Q)
open EveningC (Read)
open EveningC.Fields (slotInput operand needs)
open _root_.W2.Stream (Event Posting Ended Place pack load fill pull deposit take store stage
  emit fetch live receiver prefixAt byCut loadData)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem support (f g : F) : needs f g ↔ ∃ t, operand f t ∧ t.field = g := by
  constructor
  · rintro (eq|⟨k,rfl,rfl⟩)
    · subst g
      cases f with
      | x w => exact ⟨.x w,.inr ⟨w,rfl,rfl⟩,rfl⟩
      | domain => exact ⟨.domain 0,.inl rfl,rfl⟩
      | mask => exact ⟨.mask 0,.inl rfl,rfl⟩
      | idx k => exact ⟨.idx k,.inl rfl,rfl⟩
      | weight k => exact ⟨.weight k,.inl (.inr rfl),rfl⟩
    exact ⟨.idx k,.inl (.inl rfl),rfl⟩
  rintro ⟨t,hit,rfl⟩
  exact EveningC.Fields.operandNeeds hit

variable {B : Launch} {v : Pair.Trace B}

structure Route (u : DLayout.SharedInput B) (p : Posting v)
    (P : Program (Event p) Place Nat) (X : Execution (Event p) Nat)
    (e : Ended v) (t : Use) (f : F) : Prop where
  operand : EveningC.Fields.operand f t
  landing : Read P X (load p e.issue t.field) (pack p e.issue t.field) (e.issue.word u.bytes t.field)
  bufferRead : Read P X (pull p e.issue t.field) (fill p e.issue t.field) (e.issue.word u.bytes t.field)
  slotRead : Read P X (take p e t) (deposit p (p.done e) t.field) (e.issue.word u.bytes t.field)
  tileRead : ∀ w, f = .x w → Read P X (stage p e w) (store p e w) (e.issue.word u.bytes (.x w))
  snapshot : Read P X (fetch p e f) (emit p e f) (e.result u.bytes f)
  copied : X.cause (load p e.issue t.field) (fill p e.issue t.field)
  posted : X.cause (pull p e.issue t.field) (deposit p (p.done e) t.field)
  staged : ∀ w, f = .x w → X.cause (take p e (.x w)) (store p e w)
  used : ∀ w, f = .x w → X.cause (stage p e w) (emit p e f)
  selected : X.cause (take p e t) (emit p e f)
  copyValue : P.writeValue (fill p e.issue t.field) = X.readValue (load p e.issue t.field)
  sentValue : P.writeValue (deposit p (p.done e) t.field) = X.readValue (pull p e.issue t.field)
  savedValue : ∀ w, f = .x w → P.writeValue (store p e w) = X.readValue (take p e (.x w))
  ordered : X.cause (pack p e.issue t.field) (fetch p e f)

structure Result (u : DLayout.SharedInput B) (p : Posting v)
    (P : Program (Event p) Place Nat) (X : Execution (Event p) Nat)
    (e : Ended v) (f : F) : Prop where
  snapshot : Read P X (fetch p e f) (emit p e f) (e.result u.bytes f)
  route : ∀ t, operand f t → Route u p P X e t f
  computed : P.writeValue (emit p e f) = Q.compute ((u.bytes e.issue.d).input e.issue.r)
    (fun t => X.readValue (take p e t)) (fun w => X.readValue (stage p e w)) f
  locality : ∀ (s : Use → Nat) (y : XWord → Nat),
    (∀ t, slotInput f t → s t = X.readValue (take p e t)) →
    (∀ w, f = .x w → y w = X.readValue (stage p e w)) →
    P.writeValue (emit p e f) = Q.compute ((u.bytes e.issue.d).input e.issue.r) s y f

section
variable {u : DLayout.SharedInput B} {p : Posting v} {P : Program (Event p) Place Nat}
    {X : Execution (Event p) Nat} {R : Event p → Event p → Prop} {e : Ended v} {f : F}

theorem Result.ordered (r : Result u p P X e f) (g : F) (hit : needs f g) :
    X.cause (pack p e.issue g) (fetch p e f) := by
  obtain ⟨t,dep,rfl⟩ := (support f g).mp hit
  exact (r.route t dep).ordered

theorem Result.used (r : Result u p P X e f) (w : XWord) (hit : f = .x w) :
    X.cause (stage p e w) (emit p e f) :=
  (r.route (.x w) (.inr ⟨w,hit,rfl⟩)).used w hit

end

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {X : Execution (Event p) Nat} {R : Event p → Event p → Prop}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

theorem cutResult {k : Nat} (ok : Consistent (ordered (prefixAt u.bytes cold p k) R) X)
    (cover : Covers (prefixAt u.bytes cold p k) X.cause)
    (deps : ∀ i j, Edge p i j → byCut sch k j → X.cause i j)
    (e : Ended v) (done : e.last < k) (f : F) :
    Result u p (ordered (prefixAt u.bytes cold p k) R) X e f := by
  have rd := cutReads u cold ok cover
  have recv := fun t w => receiver (n := k) u.bytes cold p e t w f
  have peer := fun t => rd _ ((recv t 0).1.mpr done)
  have tile := fun w => rd _ ((recv (.x w) w).2.2.1.mpr done)
  have snap := rd _ ((recv (.x 0) 0).2.2.2.2.mpr done)
  have made := (_root_.W2.Mask.wr.mp ((recv (.x 0) 0).2.2.2.1.mpr done)).1
  have saved (w : XWord) : X.cause (take p e (.x w)) (store p e w) :=
    deps _ _ (.save e w) (_root_.W2.Mask.wr.mp ((recv (.x w) w).2.1.mpr done)).1
  have arg (w : XWord) (hit : f = .x w) : X.cause (stage p e w) (emit p e f) := by
    subst f
    exact deps _ _ (.arg e w) made
  have selected (t : Use) (hit : operand f t) : X.cause (take p e t) (emit p e f) := by
    rcases hit with plain | ⟨w,eq,rfl⟩
    · exact deps _ _ (.scalar e t f plain) made
    exact ok.causeTrans (saved w) (ok.causeTrans (tile w).earlier (arg w eq))
  have applyTo (s : Use → Nat) (y : XWord → Nat)
      (use : ∀ t, slotInput f t → s t = X.readValue (take p e t))
      (read : ∀ w, f = .x w → y w = X.readValue (stage p e w)) :
      e.result u.bytes f = Q.compute ((u.bytes e.issue.d).input e.issue.r) s y f := by
    unfold _root_.W2.Stream.Ended.result
    apply EveningC.Fields.locality
    · exact fun t hit => ((use t hit).trans (peer t).loaded).symm
    exact fun w hit => ((read w hit).trans (tile w).loaded).symm
  refine ⟨snap,?_,applyTo _ _ (fun _ _ => rfl) (fun _ _ => rfl),applyTo⟩
  intro t hit
  have early := Nat.lt_trans e.after done
  obtain ⟨land0,fill0,pull0⟩ := live (n := k) u.bytes cold p e.issue t.field
  have land := rd _ (land0.mpr early)
  change Read _ X (load p e.issue t.field) (pack p e.issue t.field)
    ((sch).value (pack p e.issue t.field)) at land
  rw [loadData] at land
  have buf := rd _ (pull0.mpr early)
  have copied := deps _ _ (.input e.issue t.field) (_root_.W2.Mask.wr.mp (fill0.mpr early)).1
  have ready := _root_.W2.Stream.posted (n := k) u.bytes cold p (p.done e) t.field
  have sent := deps _ _ (.post (p.done e) t.field)
    (_root_.W2.Mask.wr.mp (ready.mpr (Nat.lt_trans (p.prior e) done))).1
  have used := selected t hit
  refine ⟨hit,land,buf,peer t,fun w _ => tile w,snap,copied,sent,fun w _ => saved w,
    arg,used,land.loaded.symm,buf.loaded.symm,fun w _ => (peer (.x w)).loaded.symm,?_⟩
  exact ok.causeTrans land.earlier (ok.causeTrans copied (ok.causeTrans buf.earlier
    (ok.causeTrans sent (ok.causeTrans (peer t).earlier (ok.causeTrans used snap.earlier)))))

#assert_proof_axioms support
#assert_proof_axioms Result.ordered
#assert_proof_axioms Result.used
#assert_proof_axioms cutResult
#print axioms cutResult
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
