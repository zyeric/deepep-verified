import AHPaymentTime

/-! The timestamp advances even on an equal-valued or failed poll.
Other warps cannot refresh it. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)



def Polls (w : W) (l : List Tag) := ∃ k, Tag.observe w k ∈ l

@[simp] theorem pollsAppend {p q} : Polls w (p ++ q) ↔ Polls w p ∨ Polls w q := by
  simp only [Polls,List.mem_append,exists_or]

theorem noWireRead (w : W) (x y : Wire) : ¬ Polls w (wireTags x y) := by
  simp only [wireTags,pollsAppend]
  split <;> split <;> simp [Polls,List.mem_replicate]

theorem noMarkRead (w : W) (a : Input) (d : D) (s : S) (x y : World) (k : Site) :
    ¬ Polls w (markTags a d s x y k) := by
  cases k <;> simp only [markTags]
  all_goals first | simp [Polls] | split <;> simp [Polls]

theorem noScanRead (w : W) (s : S) (b : Scanner) (p : Ports) (o : ScanRead) :
    ¬ Polls w (scanTags s b p o) := by
  simp only [scanTags]
  split
  · simp [Polls]
  split
  · cases b.flags with
    | none => simp [Polls]
    | some f => dsimp only; split <;> simp [Polls]
  simp [Polls]

theorem noRowRead (w : W) (a : Input) (d : D) (x : World) (k : Site) (o : Values) :
    ¬ Polls w (ownerTags a d x k o) := by
  rcases selectRow a d x k o with ⟨_,off⟩ | ⟨r,_,_,eq⟩
  · rw [off]; simp [Polls]
  rw [eq]
  unfold peerTags
  split
  · simp [Polls]
  split <;> simp [Polls]

theorem readsIff : Polls w (expected u d s i) ↔ Request u d s w i := by
  have scan : ¬ Polls w (if u.site i = .scan d then scanTags s (board u d i) ((u.state i).ports d)
      (scanRead (u.values i) d) else []) := by
    split
    · exact noScanRead _ _ _ _ _
    · simp [Polls]
  simp only [expected,controls,txTags,pollsAppend,noRowRead,scan,noWireRead,noMarkRead,or_false]
  rcases requests u d s i with ⟨none,absent⟩ | ⟨j,req,hit⟩
  · rw [none]; simp [Polls,absent]
  rw [hit]
  simp only [Polls,List.mem_singleton,Tag.observe.injEq,exists_eq_right]
  constructor
  · intro eq; rw [eq]; exact req
  · intro read; exact exclusive read req

theorem pollEvent : Polls w (tags s o) ↔ ∃ p, joint o s = .observe w p := by
  cases o with
  | receive => simp [Polls,tags,joint]
  | senders f =>
    simp only [tags,joint]
    cases f s with
    | coord p => cases p <;> simp [Polls,tag]
    | observe => simp [Polls,tag,eq_comm]
    | _ => simp [Polls,tag]

theorem sameCache (edge : Step g x op y)
    (off : ¬∃ p, op = .observe w p) : y.cache w = x.cache w := by
  cases edge with
  | @observe j pay _ =>
    have ne : w ≠ j := by rintro rfl; exact off ⟨pay,rfl⟩
    simp [CommVerify.Completion.bind,ne]
  | _ => rfl

theorem quietCache (path : Prefix (link a c d) (a.policy d) v fs)
    (steps : Segment a c d v t xs) (off : ¬Polls w (labels s xs)) :
    (t.input s).cache w = (v.input s).cache w := by
  induction steps with
  | initial => rfl
  | @append p q old act prior edge ih =>
    rw [labels,List.flatMap_append,List.flatMap_singleton,pollsAppend,pollEvent] at off
    have last := (ForwardCredit.Joint.split (InFlight.Product.project (concat path prior) s).1
      (ForwardCredit.Pipeline.forward edge)).2 s
    exact (sameCache last (fun yes => off (.inr yes))).trans (ih (fun yes => off (.inl yes)))

theorem pollBound (path : Prefix (link a c d) (a.policy d) v fs)
    (steps : Segment a c d v t xs) (seen : Polls w (labels s xs)) :
    fs.length < stamp (t.input s) w := by
  induction steps with
  | initial => simp [labels,Polls] at seen
  | @append p q old act prior edge ih =>
    rw [labels,List.flatMap_append,List.flatMap_singleton,pollsAppend,pollEvent] at seen
    have before := concat path prior
    have col := InFlight.Product.project before s
    have last := (ForwardCredit.Joint.split col.1 (ForwardCredit.Pipeline.forward edge)).2 s
    rcases seen with early | ⟨pay,read⟩
    · exact Nat.lt_of_lt_of_le (ih early) (ForwardCredit.stampMono w col.2.reachable last)
    have time := (((ForwardCredit.Pipeline.safety (layout _ _ _) before).1 s).2)
    rw [read] at last
    generalize p.input s = x, q.input s = y at last time ⊢
    cases last
    simp [stamp,time]; omega

#assert_proof_axioms readsIff
#assert_proof_axioms quietCache
#assert_proof_axioms pollBound
end Q1.Progress.CreditBridge.Lift
