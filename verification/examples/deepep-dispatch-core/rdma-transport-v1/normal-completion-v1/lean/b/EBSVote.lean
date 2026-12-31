import EBSScan

/-! A scan close carries its actual issue clock. The source is allowed to
return any earlier reported value at a load. A lane-local empty pass must
coincide with global closure, since the target stops on an empty pass. -/
namespace Q1.Progress.Output.Evening.Sender
open CommVerify.DeepEP.Normal
open CommVerify.Readers (Credit)
open CommVerify.Readers.History (tick)
open N9.CoordinatorWindow.Projected (activeLane lane_source_active)
open CreditBridge (board raw)
open CreditBridge.Lift (Aligned cursor awaiting scanTags ReadAt possible)
open Extra.Fifo (report)

variable {s : S} {g : Config} {p : Ports} {b b' : Scanner}
  {z : Book} {i : Nat}

def post (z : Book) (v : Credit 8) (i : Nat) : Book :=
  {z with cell := v, clock := i, issues := if z.cell.head < v.head then
    ⟨z.cell,v,z.done,i⟩ :: z.issues else z.issues}

theorem postEntries (z : Book) (v : Credit 8) (i : Nat) :
    Chain.Channel.entries (post z v i) =
      Chain.Channel.entries z ++ addition i z.cell.head v.head := by
  by_cases h : z.cell.head < v.head <;> simp [post,Chain.Channel.entries,addition,h]

theorem commit (h : View s b p z) (time : z.clock ≤ i) {next : Credit 8}
    (e : z.cell.coordinate .minimum g.chunk .finish = some next)
    (mapped : Aligned s b' next)
    (reports : next.reported = z.cell.reported) (flags : next.retired = z.cell.retired) :
    Scanned g s b b' p i z [.commit i] := by
  have play : tick g (.commit i) z = some (post z next i) := by
    simp only [tick,ite_eq_left time,e]
    rfl
  refine ⟨post z next i,one play,⟨mapped,?_,?_,h.done⟩,Nat.le_refl _,rfl,?_⟩
  · exact fun r => (congrFun reports r).trans (h.reported r)
  · exact fun r => (congrFun flags r).trans (h.retired r)
  · rw [postEntries,h.scan.issued,mapped.issued]

theorem close (h : View s b p z) (time : z.clock ≤ i) (chunk : g.chunk = 2)
    (on : b.exited = false) (endAt : b.cursor = 8) (blank : b.flags = none)
    (together : b.sample (activeLane s) = none → b.empty = true) :
    Scanned g s b b.finish p i z [.commit i] := by
  obtain ⟨issued,pos,wait,sample,exit⟩ := h.scan
  simp [cursor,awaiting,blank,endAt] at pos wait
  cases empty : b.empty with
  | true =>
    have no := (Scanner.empty_iff b).mp empty (activeLane s)
    have step : z.cell.coordinate .minimum g.chunk .finish =
        some {z.cell with stopped := true} := by
      simp [Credit.coordinate,exit,on,pos,wait,sample,no]
    refine commit h time step ?_ rfl rfl
    constructor <;> simp [cursor,awaiting,Scanner.finish,empty,issued,pos,wait,sample,blank,endAt]
  | false =>
    cases obs : b.sample (activeLane s) with
    | none => exact (Bool.false_ne_true (empty.symm.trans (together obs))).elim
    | some m =>
      let t := {z.cell with
        head := Credit.commitHead .minimum 2 z.cell.head m
        cursor := 0
        sample := none}
      have step : z.cell.coordinate .minimum g.chunk .finish = some t := by
        simp [t,Credit.coordinate,exit,on,pos,wait,sample,obs,chunk]
      refine commit h time step ?_ rfl rfl
      constructor <;> simp [t,cursor,awaiting,Scanner.finish,Scanner.paid,obs,empty,issued,wait,exit,on]

variable {a : Input} {u : Run a} {d : D}

/-- Only the loads and closes of this one column matter to history replay.
The ordinary F2 read contract implies these conditions. -/
structure Asked (u : Run a) (d : D) (s : S) (i : Nat) : Prop where
  scan : ∀ r, (u.state i).asks a (activeLane s) (u.site i) = some (.report d r s) →
    ∃ j, j ≤ i ∧ report u d s r j = raw u d s r i
  exit : u.site i = .scan d → (board u d i).exited = false → (board u d i).cursor = 8 →
    (board u d i).sample (activeLane s) = none → (board u d i).empty = true

theorem asked (h : ReadAt u d i) (s : S) : Asked u d s i :=
  ⟨h.scan s,fun site live full => h.exit site live full s⟩

def Stored (u : Run a) (d : D) (s : S) (i : Nat) (z : Book) :=
  ∀ j, j ≤ i → ∀ r, report u d s r j ∈ z.seen r

theorem scan (init : u.state 0 = World.initial a) (ok : Asked u d s i)
    (h : View s (board u d i) ((u.state i).ports d) z) (seen : Stored u d s i z)
    (time : z.clock ≤ i) (chunk : g.chunk = 2) :
    Scanned g s (board u d i) (board u d (i+1)) ((u.state i).ports d) i z (votes u d s i) := by
  by_cases site : u.site i = .scan d
  · rw [votes,ite_eq_left site,show board u d (i+1) = _ from Extra.scanStep d i site]
    let b := board u d i
    let p := (u.state i).ports d
    let o := scanRead (u.values i) d
    change Scanned g s b (b.tick p o) p i z (polls i s b p o)
    cases on : b.exited with
    | true =>
      simp only [Scanner.tick,polls,scanTags,on,↓reduceIte]
      exact quiet g h time rfl h.scan
    | false =>
      by_cases small : b.cursor < 8
      · let r : R := ⟨b.cursor,small⟩
        cases held : b.flags with
        | none =>
          simp only [Scanner.tick,polls,scanTags,on,Bool.false_eq_true,↓reduceIte,small,held]
          exact readFlag g h time on rfl held o
        | some f =>
          simp only [Scanner.tick,polls,scanTags,on,Bool.false_eq_true,↓reduceIte,small,held]
          cases yes : f (activeLane s) with
          | true => exact skip g h time held yes o r
          | false =>
            have ask : (u.state i).asks a (activeLane s) (u.site i) = some (.report d r s) := by
              have live : ((u.state i).scan d).exited = false := on
              have eq : ((u.state i).scan d).cursor = r.val := rfl
              have flags : ((u.state i).scan d).flags = some f := held
              simp [World.asks,site,live,eq,flags,yes]
            obtain ⟨j,le,eq⟩ := ok.scan r ask
            have mem := seen j le r
            rw [eq] at mem
            apply readHead g h time on (r := r) rfl held yes o
            simp only [o,scanRead,lane_source_active]
            exact mem
      · have limit : b.cursor ≤ 8 := (((u.sound i).scan d).columns s).cursorBound
        have atEnd : b.cursor = 8 := Nat.le_antisymm limit (Nat.le_of_not_gt small)
        have clear : b.flags = none := by
          cases flag : b.flags with
          | none => rfl
          | some f => exact False.elim (small (possible u d init i f flag))
        simp only [Scanner.tick,polls,scanTags,on,Bool.false_eq_true,↓reduceIte,small,dite_false]
        exact close h time chunk on atEnd clear (ok.exit site on atEnd)
  rw [votes,ite_eq_right site,show board u d (i+1) = _ from Extra.scanFrame d i site]
  exact quiet g h time rfl h.scan

#assert_proof_axioms commit
#assert_proof_axioms close
#assert_proof_axioms scan
#print axioms scan
end Q1.Progress.Output.Evening.Sender
