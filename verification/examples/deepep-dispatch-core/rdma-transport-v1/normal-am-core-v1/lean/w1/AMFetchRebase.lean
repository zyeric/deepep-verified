import AMFetchCase
import DEqualCut

/-! A construction cut need not be the first completion. The same
row in every later model already has both reads at first completion. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 23000000

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}

theorem constructionGate (cut : FetchCut.Interior z) (x : Direct.Row v d n) (f : F) :
    (∀ k, W2.Full.prefixAt z k (queueRead z x f) ↔ n ≤ k) ↔ First v n := by
  have whenLive := (queueOutside cut x f).2
  exact ⟨fun all => ⟨done,fun k stop => (all k).mp ((whenLive k).mpr stop)⟩,
    fun first k => (whenLive k).trans (first.iff h.cold k).symm⟩

def LaterFetch (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (x : Direct.Row v d n) (f : F) (m : Nat) :=
  ∃ ready : Provider v m, ∃ stop : v.Finished m, ∃ y : Direct.Row v d m,
    let q := W2.Rise.model u fit ready stop
    let dev := queueRead q y f
    let host := DHost.sample (q.observers.host d) y f
    let live := W2.Full.prefixAt q
    y.r = x.r ∧ y.item = x.item ∧ host ≠ dev ∧
    live n dev ∧ live n host ∧ (∀ k, live k dev ↔ n ≤ k) ∧
    ¬ (∀ k, live k dev ↔ m ≤ k)

theorem laterFetch (main : Endpoint z) (x : Direct.Row v d n) (f : F)
    (m : Nat) (later : n < m) : LaterFetch u fit x f m := by
  have first := main.progress.first
  have stop := (first.iff h.cold m).mp (Nat.le_of_lt later)
  have ready := main.progress.readings m
  let y : Direct.Row v d m :=
    ⟨x.r,x.item,CompletedCuts.actual done.complete stop.complete x.actual⟩
  obtain ⟨ne,_,_,_,gate⟩ := canonicalFetch u fit ready stop y f
  have live := (gate n).1.mpr done
  exact ⟨ready,stop,y,rfl,rfl,ne,live,(gate n).2.mp live,
    fun k => (gate k).1.trans (first.iff h.cold k).symm,
    fun wrong => Nat.not_le_of_lt later ((wrong n).mp live)⟩

open AM.One (bad fits)
theorem laterExample :
    ∃ w n, ∃ ok : Provider w n, ∃ first : First w n,
      let q := W2.Rise.model One.u fits ok first.1
      ∃ a : Visit w 0 n, ∃ k, FetchGap q a k (.x 7) 14 ∧
        ∀ m, n < m → LaterFetch One.u fits a.row (.x 7) m := by
  obtain ⟨_,_,_,_,_,k,after⟩ := One.separation
  obtain ⟨_,w,n,ok,first,_,_,a,_,_,_,_,hit,_⟩ := after k (Nat.le_refl _)
  obtain ⟨b,_,_,_,gap⟩ := gapOfVisible (canonicalInterior One.u fits ok first.1)
    a.endpoint (canonicalHost One.u fits ok first.1) a.prior hit
  exact ⟨w,n,ok,first,b,k,gap,laterFetch a.endpoint b.row (.x 7)⟩

#assert_proof_axioms constructionGate
#assert_proof_axioms laterFetch
#assert_proof_axioms laterExample
#print axioms constructionGate
#print axioms laterExample
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
