import O1Ledger
import O1Final

/-! Total executable interface for a finite prefix. Out-of-range lookups
return none. Decoding is proved against the native event relation. -/
namespace Q1.Progress.Output

def Mark.entry (B : Launch) (d : D) (p : Point) (m : Mark) : Item :=
  ⟨p,m.source,m.ticket,(((B.slice p.channel).tokens d m.source)[m.ticket]?).getD 0,m.clock⟩

variable {B : Launch} (v : Pair.Trace B) (d : D) (r : R) (n : Nat)

def recover (p : Point) :=
  ((ledger (v.channel p.channel) d r n)[p.index]?).map (Mark.entry B d p)

variable {v d r n} {p : Point} {e : Item}

theorem readItem (cold : v.state 0 = Pair.initial B) (h : Actual v d r n e) :
    recover v d r n e.point = some e := by
  have idx := h.locate
  let a := B.slice e.point.channel
  have found : (a.tokens d e.source)[e.ticket]? = some e.token := by
    rw [← idx,List.getElem?_eq_getElem (a.ticket_lt h.member),a.lookup h.member]
  rw [recover,actualMark cold h,Option.map_some,Mark.entry]
  change some (Item.mk _ _ _ (((a.tokens d e.source)[e.ticket]?).getD 0) _) = _
  rw [found]
  rfl

theorem missing (cold : v.state 0 = Pair.initial B) (off : ¬ Consumed v d r n p) :
    recover v d r n p = none := by
  have le : (ledger (v.channel p.channel) d r n).length ≤ p.index := by
    rw [ledgerSize (congrFun cold _)]
    exact Nat.le_of_not_gt off
  rw [recover,List.getElem?_eq_none le]; rfl

theorem recover_iff (cold : v.state 0 = Pair.initial B) :
    recover v d r n p = some e ↔ Actual v d r n e ∧ e.point = p := by
  constructor
  · intro eq
    by_cases on : Consumed v d r n p
    · obtain ⟨z,h,rfl⟩ := origin cold on
      rw [readItem cold h] at eq
      cases Option.some.inj eq
      exact ⟨h,rfl⟩
    · rw [missing cold on] at eq
      contradiction
  · rintro ⟨h,rfl⟩
    exact readItem cold h

theorem stable {m} (cold : v.state 0 = Pair.initial B) (le : n ≤ m)
    (eq : recover v d r n p = some e) : recover v d r m p = some e := by
  obtain ⟨h,rfl⟩ := (recover_iff cold).mp eq
  exact readItem cold ⟨h.member,h.locate,h.action,Nat.lt_of_lt_of_le h.consumed (takenMono _ _ _ _ _ le)⟩

#assert_proof_axioms recover_iff
#assert_proof_axioms stable
end Q1.Progress.Output
