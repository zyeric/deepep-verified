import BGrant
import BComposition
import BExact

/-! A real two-channel launch. Each channel has five tickets per source
at domain zero. Reader zero takes the copy path and reader one the skip path. -/
namespace Q1.Progress.Native

theorem reserved {a : Input} {x y : World} {o : Attempt} {d : D} {s : S} {t : Nat}
    (read : Samples a x o d s t) (f : Frame a x o y) :
    Packed x y s t ↔ ∀ e, t ∈ a.tokens e s →
        a.ticket e s t < (y.tx s).cache e (Input.warp t) + 4 := by
  have small := ((a.mem _ _ _).mp read.route).1
  simp only [Packed,read.openToken,true_and,f.tx,read.site,Site.tx,ite_true,Tx.attempt,small,
    read.prior,and_self,Tx.reserve,decide_eq_true_eq,Tx.fits]

namespace Trial

def launch : Launch := ⟨fun _ => 10,fun _ => 5,fun _ d _ => if d = 0 then 1 else 0,0⟩

def ask (s : S) (value : Nat) : Attempt := ⟨.start s 4,fun _ => some value⟩

theorem size (c : D) (s : S) :
    (launch.slice c).count s = 5 ∧ (launch.slice c).total 0 s = 5 ∧
    (launch.slice c).total 1 s = 0 := by decide +revert

theorem hits (c : D) (s : S) :
    4 ∈ (launch.slice c).tokens 0 s ∧ (launch.slice c).ticket 0 s 4 = 4 ∧
    0 ∈ (launch.slice c).tokens 0 s ∧ (launch.slice c).ticket 0 s 0 = 0 ∧
    ((launch.slice c).cfg 0 0).routed s 0 = true ∧
    ((launch.slice c).cfg 0 1).routed s 0 = false := by decide +revert

theorem unique (c : D) (s : S) (d : D) (hit : 4 ∈ (launch.slice c).tokens d s) :
    d = 0 := by
  rcases two d with eq|eq
  · exact eq
  · subst d
    have := (launch.slice c).ticket_lt hit
    rw [(size c s).2.2] at this
    omega

theorem prior (x : Tx) (a : Input) (s : S) : x.prior a s 4 := by
  intro t ht warp
  have h := List.mem_range.mp ht
  have w : t % 7 = 4 := congrArg Fin.val warp
  omega

theorem admitAt {c : D} {s : S} {x y : World}
    (hx : World.Reach (launch.slice c) x)
    (zero : (x.tx s).cache 0 (Input.warp 4) = 0)
    (openToken : (x.tx s).packed 4 = false)
    (higher : 2 ≤ x.heads s 0)
    (fire : World.tick (launch.slice c) (ask s 1) x = some y) :
    Samples (launch.slice c) x (ask s 1) 0 s 4 ∧
    creditRead (launch.slice c) x (ask s 1) s 0 = 1 ∧
    (y.tx s).cache 0 (Input.warp 4) = 1 ∧ Packed x y s 4 := by
  have f := frame hx fire
  have read : Samples (launch.slice c) x (ask s 1) 0 s 4 :=
    ⟨rfl,(hits c s).1,openToken,prior _ _ _,by rw [zero,(hits c s).2.1]; exact Nat.le_refl _⟩
  have one : creditRead (launch.slice c) x (ask s 1) s 0 = 1 := by
    rw [read.value]
    exact Nat.min_eq_left (show 1 ≤ x.heads s 0 by omega)
  have cache := (read.cache f).trans one
  refine ⟨read,one,cache,(reserved read f).mpr ?_⟩
  intro d h
  rw [unique c s d h,(hits c s).2.1,cache]
  decide

#assert_proof_axioms reserved
#assert_proof_axioms size
#assert_proof_axioms hits
#assert_proof_axioms unique
#assert_proof_axioms prior
#assert_proof_axioms admitAt
end Trial
end Q1.Progress.Native
