import O1CellValue

/-! Non-vacuity of the stronger logical client. One serial owner for
each abstract, uniform-sized cell. This extra model order is explicit.
No claim that tiles, proxy domains or nodes have such owners on hardware.
Only cells visited by the consumed projection have active operations. -/
namespace Q1.Progress.Output.Direct.Ideal
open CommVerify.EventGraph
open scoped Classical
variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}

inductive Op (v : Pair.Trace B) (d : D) (n : Nat)
  | put (z : Cell) (q : Nat)
  | get (x : Row v d n) (t : Stage)

abbrev mapping (v : Pair.Trace B) (d : D) (n : Nat) : Map v d n (Op v d n) Cell :=
  ⟨id,Op.put,Op.get⟩

def Present (v : Pair.Trace B) (d : D) (n : Nat) (z : Cell) (q : Nat) :=
  ∃ x : Row v d n, ∃ t, cell x t = z ∧ ticket x t = q

noncomputable def access : Op v d n → Access
  | .put z q => if Present v d n z q then .write else .other
  | .get .. => .read

def address : Op v d n → Cell
  | .put z _ => z
  | .get x t => cell x t

def stamp : Op v d n → Nat
  | .put _ q => 2*q
  | .get x t => 2*ticket x t+1

def earlier (e f : Op v d n) := address e = address f ∧ stamp e < stamp f

noncomputable def word (a : Bytes B d) : Op v d n → Nat
  | .put z q => if h : Present v d n z q then payload a h.choose h.choose_spec.choose else 0
  | .get .. => 0

theorem data (a : Bytes B d) (x : Row v d n) (t : Stage) :
    word a ((mapping v d n).writer x t) = payload a x t := by
  have existsAt : Present v d n (cell x t) (ticket x t) := ⟨x,t,rfl,rfl⟩
  change word a (Op.put (v := v) (d := d) (n := n) (cell x t) (ticket x t)) = _
  rw [word,dite_eq_left existsAt]
  exact unique a existsAt.choose_spec.choose_spec.1 existsAt.choose_spec.choose_spec.2

def rf : Op v d n → Op v d n
  | .get x t => .put (cell x t) (ticket x t)
  | .put z q => .put z q

noncomputable def program (v : Pair.Trace B) (n : Nat) (a : Bytes B d) : Program (Op v d n) Cell Nat :=
  ⟨access,address,word a,earlier,fun _ => False,fun _ => False,fun _ _ => False,fun _ => False⟩

noncomputable def execution (v : Pair.Trace B) (n : Nat) (a : Bytes B d) : Execution (Op v d n) Nat :=
  ⟨rf,fun e => word a (rf e),
    fun i j => access i = .write ∧ access j = .write ∧ earlier i j,earlier⟩

theorem written (x : Row v d n) (t) : access ((mapping v d n).writer x t) = .write := by
  have valid : Present v d n (cell x t) (ticket x t) := ⟨x,t,rfl,rfl⟩
  change access (Op.put (v := v) (d := d) (n := n) (cell x t) (ticket x t)) = _
  rw [access,ite_eq_left valid]

theorem readStamp {e : Op v d n} (h : access e = .read) :
    access (rf e) = .write ∧ address (rf e) = address e ∧ stamp e = stamp (rf e)+1 := by
  cases e with
  | put z q => simp only [access] at h; split at h <;> contradiction
  | get x t => exact ⟨written x t,rfl,rfl⟩

theorem beforeTrans {i j k : Op v d n} (x : earlier i j) (y : earlier j k) : earlier i k :=
  ⟨x.1.trans y.1,Nat.lt_trans x.2 y.2⟩

theorem consistent (v : Pair.Trace B) (n : Nat) (a : Bytes B d) :
    Consistent (program v n a) (execution v n a) where
  rfIsWrite h := (readStamp h).1
  rfSameAddress h := (readStamp h).2.1
  valueAgreement _ := rfl
  programOrderCausal p := p
  directSyncCausal _ h := False.elim h
  causeTrans x y := beforeTrans x y
  causeIrrefl _ h := Nat.lt_irrefl _ h.2
  coherenceTyped h := ⟨h.1,h.2.1,h.2.2.1⟩
  coherenceTrans x y := ⟨x.1,y.2.1,beforeTrans x.2.2 y.2.2⟩
  coherenceIrrefl _ h := Nat.lt_irrefl _ h.2.2.2
  coherenceTotal := by
    intro i j wi wj loc ne
    rcases Nat.lt_trichotomy (stamp i) (stamp j) with lt|eq|gt
    · exact .inl ⟨wi,wj,loc,lt⟩
    · cases i <;> cases j <;> try contradiction
      simp only [program,address] at loc
      simp only [stamp] at eq
      cases loc
      exact (ne (by congr 1; omega)).elim
    · exact .inr ⟨wj,wi,loc.symm,gt⟩
  causalWritesCoherent wi wj _ p := ⟨wi,wj,p⟩
  initializationCoherent _ _ _ h := False.elim h
  noCommunicationCycle := by
    intro i j cause com
    have lt : stamp i < stamp j := cause.2
    cases com with
    | readsFrom read =>
      have eq := (readStamp read).2.2
      change stamp _ < stamp (rf _) at lt
      omega
    | fromRead read co =>
      have eq := (readStamp read).2.2
      have hi : stamp (rf _) < stamp _ := co.2.2.2
      omega

#assert_proof_axioms data
#assert_proof_axioms consistent
#print axioms consistent
end Q1.Progress.Output.Direct.Ideal
