import EVSourceSeeds

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program Consistent)
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {p : Posting v}

namespace SourceCells

variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "rank0" => W2.Full.rank fit h done cells0
local notation "ce" => EveningC.Reference.Event v n

theorem outputRank (d : D) (x : Direct.Row v d n) (f : F) :
    (rank0).level (((model0).source.m d).writer x (.output f)) = 2 := by
  let view := (model0).placed.view (rings u h done fit)
  have walk := DLayout.aligned (u.bytes d) (view.controls d).layout h.cold
    done.complete (view.controls d).votes
  obtain ⟨⟨c,j⟩,_,loc⟩ := Capture.locate walk x
  have dest := ((view.port d).capture.locations (x := x) loc f).2.1
  have eq := ((model0).checked.1.same d x f).1.trans dest
  rw [eq]
  rfl

theorem notEarly {e : (model0).source.g.E} {i : Event p} (tag : e.1 = false)
    (m : Channel.Image p (model0).source i e) : 2 ≤ (rank0).level e := by
  cases m with
  | rd port =>
    obtain ⟨d,x,t|f⟩ := port
    · cases t with
      | output f =>
        have source := readDevice x (.output f) (model0).source
        exact Nat.le_trans (Nat.le_of_eq (outputRank u fit h done d x.row f).symm)
          (rises u fit h done source.earlier)
      | _ => exact False.elim ((by decide : true ≠ false) tag)
    exact False.elim ((by decide : true ≠ false) tag)
  | wr port =>
    obtain ⟨d,x,t|f⟩ := port
    · cases t with
      | output f => exact Nat.le_of_eq (outputRank u fit h done d x.row f).symm
      | _ => exact False.elim ((by decide : true ≠ false) tag)
    exact False.elim ((by decide : true ≠ false) tag)

theorem stays {e f : (model0).source.g.E} (tag : e.1 = false)
    (edge : (model0).source.g.p.programOrder e f) : f.1 = false := by
  rcases edge with old | ⟨d,x,t,k,_,rfl,rfl⟩
  · cases old
    exact tag
  cases t <;> exact False.elim ((by decide : true ≠ false) tag)

#assert_proof_axioms outputRank
#assert_proof_axioms notEarly
#assert_proof_axioms stays
end SourceCells
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
