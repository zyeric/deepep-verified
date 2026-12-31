import O1Entry

/-! Executable push-only observation. It emits nothing for an idle offer,
a failed poll, or a skip. It never renumbers the original clock. -/
namespace Q1.Progress.Output
open N9.ForwarderBatch (Event)

structure Mark where
  source : S
  ticket : Nat
  clock : Nat
  deriving DecidableEq, Repr

def stamp (i : Nat) : Option Event → Option Mark
  | some (.copyToNvl s q _) => some ⟨s,q,i⟩
  | _ => none

variable {a : Input} (u : Run a) (d : D) (r : R)

def log (n : Nat) := (List.range n).filterMap fun i => stamp i (u.event d r i)
def ledger (n : Nat) := (log u d r n).take (taken u d r n)

theorem append (n : Nat) :
    log u d r (n+1) = log u d r n ++ (stamp n (u.event d r n)).toList := by
  rw [log,log,List.range_succ,List.filterMap_append]
  simp only [List.filterMap_cons,List.filterMap_nil]
  cases stamp n (u.event d r n) <;> rfl

variable {u d r} {s : S} {n j q i : Nat}

theorem logSize (cold : u.state 0 = World.initial a) (d r n) :
    (log u d r n).length = issued u d r n := by
  induction n with
  | zero => rw [log,issued,Run.owner,cold]; rfl
  | succ n ih =>
    rw [append,List.length_append,ih]
    have le := issuedMono u d r n (n+1) (Nat.le_succ _)
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · have no : stamp n (u.event d r n) = none := by
        cases tag : u.event d r n with
        | none => rfl
        | some ev =>
          cases ev <;> try rfl
          have := (copyStep tag).2.2.2.2.2.2
          omega
      rw [no,eq]; rfl
    · obtain ⟨s,q,h⟩ := issuedAt (u := u) (d := d) (r := r)
        (show Extra.Fifo.Cross (issued u d r) n (issued u d r n) from ⟨Nat.le_refl _,lt⟩)
      rw [h.event,(copyStep h.event).2.2.2.2.2.2]
      rfl

theorem Copy.located (cold : u.state 0 = World.initial a)
    (copy : Copy u d r s q j i) (lt : i < n) :
    (log u d r n)[j]? = some ⟨s,q,i⟩ := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [append]
    by_cases eq : i = n
    · subst n
      rw [copy.event,List.getElem?_append_right (by rw [logSize cold,copy.index]; exact Nat.le_refl _),
        logSize cold,copy.index,Nat.sub_self]
      rfl
    · have before : i < n := by omega
      have bound := (List.getElem?_eq_some_iff.mp (ih before)).choose
      rw [List.getElem?_append_left bound]
      exact ih before

theorem ledgerSize (cold : u.state 0 = World.initial a) (d r n) :
    (ledger u d r n).length = taken u d r n := by
  rw [ledger,List.length_take,logSize cold]
  apply Nat.min_eq_left
  by_cases z : taken u d r n = 0
  · rw [z]; exact Nat.zero_le _
  have lt : taken u d r n - 1 < taken u d r n := by omega
  obtain ⟨_,_,_,i,_,_,_,f,fn,h⟩ := path cold lt
  have g := h.order
  have hi := Nat.lt_of_lt_of_le h.copy.output.2 (issuedMono u d r (i+1) n (by omega))
  omega

theorem actualMark {B : Launch} {v : Pair.Trace B} {e : Item}
    (cold : v.state 0 = Pair.initial B) (h : Actual v d r n e) :
    (ledger (v.channel e.point.channel) d r n)[e.point.index]? =
      some ⟨e.source,e.ticket,e.clock⟩ := by
  obtain ⟨b,k,p,l,f,fn,route⟩ := h.lifetime cold
  have g := route.order
  rw [ledger,List.getElem?_take_of_lt h.consumed]
  exact h.action.located (congrFun cold _) (by omega)

#assert_proof_axioms logSize
#assert_proof_axioms ledgerSize
#assert_proof_axioms actualMark
end Q1.Progress.Output
