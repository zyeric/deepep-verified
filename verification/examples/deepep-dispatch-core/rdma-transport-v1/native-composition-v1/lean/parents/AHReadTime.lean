import AHPolls

/-! A named F2 read is the last request by this B warp, even if other
warps read the same amount or this warp repeats the value. -/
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



theorem readTime (path : Coupled u c d n t fs) (lt : i < n)
    (req : Request u d s w i) (off : ∀ j, i < j → j < n → ¬ Request u d s w j)
    (clock : ((t.input s).cache w).readAt = some k) :
    During u c d i fs k := by
  induction path with
  | initial => omega
  | @more j p f q xs old steps here tags ih =>
    by_cases eq : i = j
    · subst j
      have seen := readsIff.mpr req
      rw [←tags s] at seen
      have lo := pollBound old.path steps seen
      have after := concat old.path steps
      have time := ((ForwardCredit.Pipeline.safety (layout _ _ _) after).1 s).2
      have hi := ForwardCredit.clockBound (InFlight.Product.project after s).2.reachable w
      simp only [stamp,clock,Option.map_some,Option.getD_some,time,List.length_append] at lo hi
      exact ⟨p,f,q,xs,[],old,steps,here,tags,(List.append_nil _).symm,by omega,by omega⟩
    have quiet : ¬Polls w (labels s xs) := by
      rw [tags,readsIff]
      exact off j (by omega) (by omega)
    rw [quietCache old.path steps quiet] at clock
    exact (ih (by omega) (fun l after before => off l after (by omega)) clock).append xs

theorem lastRequest {token mark pack : Nat} (atMark : Mark u d s mark (a.ticket d s token))
    (paid : Authority u d s token pack q)
    (last : ∀ j, i < j → j ≤ pack → ¬Request u d s (Input.warp token) j) :
    ∀ j, i < j → j < mark → ¬Request u d s (Input.warp token) j := by
  intro j lo hi
  by_cases past : j ≤ pack
  · exact last j lo past
  exact silence u d s paid.token (packedMono u s (by omega) paid.pack.2)
    (mt (coveredMono u d s (Nat.le_of_lt hi)) atMark.1)

theorem Occurs.readTime {mark : Nat}
    (occ : Occurs u c d mark s fs v xs o t) (lt : i < mark)
    (req : Request u d s w i) (last : ∀ j, i < j → j < mark → ¬Request u d s w j)
    (stampAt : ((v.input s).cache w).readAt = some k) :
    During u c d i xs k := by
  obtain ⟨⟨m,g,l,h,steps,off,eq⟩,_⟩ := occ
  have same := quietCache (w := w) (s := s) h.path steps (by rw [off]; simp [Polls])
  rw [same] at stampAt
  rw [eq]
  exact (Lift.readTime h lt req last stampAt).append l

#assert_proof_axioms readTime
#assert_proof_axioms Occurs.readTime
end Q1.Progress.CreditBridge.Lift
