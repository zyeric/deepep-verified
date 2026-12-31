import AMLandingOrder

/-! An initial landing word is covered precisely when at least
one actual receiver of that ticket completes. The receiver may be
any reader of the ticket. No posting choice or data value appears
in the final test. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
open CommVerify.DeepEP.Normal (F)
open EveningC.Reuse.Projection (Op)
open _root_.W2.Open.Landing (Ever)
open _root_.W2.Stream (Event Posting endedRow load)
set_option maxRecDepth 65536
set_option maxHeartbeats 23000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

def Delivered (v : Pair.Trace B) (d c : D) (s : S) (q : Nat) :=
  ∃ r n item, Actual v d r n item ∧ item.point.channel = c ∧
    item.source = s ∧ item.ticket = q

def LandingClear (v : Pair.Trace B) :=
  ∀ d c s q, q < 4 → Ever v d c s (q+4) → Delivered v d c s q

theorem selectedLanding (d c : D) (s : S) (q : Nat) (f : F) :
    Supplies sch (Used p) (reservedWord p d c s q f) ↔ Delivered v d c s q := by
  constructor
  · rintro ⟨z,hit,eq⟩
    cases hit with
    | input e g =>
      have id : (e.issue.d,Op.put e.issue.item.point.channel e.issue.item.source
          e.issue.item.ticket g) = (d,Op.put c s q f) := Sum.inl.inj eq
      obtain ⟨dom,rest⟩ := Prod.mk.inj id
      obtain ⟨ch,src,ticket,_⟩ := Op.put.inj rest
      subst d
      exact ⟨e.issue.r,e.last+1,e.issue.item,(e.byTime _).mp (Nat.lt_succ_self _),ch,src,ticket⟩
    | _ => cases eq
  rintro ⟨r,n,item,a,ch,src,ticket⟩
  obtain ⟨_,l⟩ := line cold a
  let row : Direct.Row v d n := ⟨r,item,a⟩
  let e := endedRow row l
  refine ⟨load p e.issue f,.input e f,?_⟩
  change Sum.inl (d,Op.put item.point.channel item.source item.ticket f) = _
  rw [ch,src,ticket]
  rfl

theorem landingGap_iff (d c : D) (s : S) (q k : Nat) (f : F) :
    FirstGap sch (Used p) (reservedWord p d c s q f) (reservedWord p d c s k f) ↔
      q < 4 ∧ k = q+4 ∧ Ever v d c s k ∧ ¬ Delivered v d c s q := by
  rw [traceGap_iff,selectedLanding]
  constructor
  · rintro ⟨pair,init,_,none⟩
    have first : Ever v d c s q := (landingWrite u cold p (f := f)).mp pair.first
    obtain ⟨step,paid⟩ := (nextLanding u cold p d c s q k f).mp pair
    exact ⟨(initialLanding u cold p first f).mp init,step,paid,none⟩
  rintro ⟨small,step,paid,none⟩
  obtain ⟨first,_,read⟩ := earlierLanding u cold p paid (by omega : q < k) (by omega) f
  exact ⟨(nextLanding u cold p d c s q k f).mpr ⟨step,paid⟩,
    (initialLanding u cold p first f).mpr small,read,none⟩

theorem landingClear_iff :
    LandingClear v ↔ ∀ d c s q t n, q < 4 →
      CreditBridge.Pack (v.channel c) s t n → t ∈ (B.slice c).tokens d s →
      (B.slice c).ticket d s t = q+4 → Delivered v d c s q := by
  constructor
  · intro clear0 d c s q t n small act mem idx
    exact clear0 d c s q small ⟨n+1,t,n,Nat.lt_succ_self _,act,mem,idx⟩
  rintro all d c s q small ⟨n,t,i,h⟩
  exact all d c s q t i small h.pack h.member h.ticket

#assert_proof_axioms selectedLanding
#assert_proof_axioms landingGap_iff
#assert_proof_axioms landingClear_iff
#print axioms landingGap_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
