import SiteControl
set_option maxRecDepth 4096

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Image
-- Last scalar in each lane. A transaction is also a read: every
-- X service must complete before the issuing lane reaches its last LDG.
def last (l : Fin 32) (part : Fin 2) : Use :=
  if h : l.val < 4 then .wt ⟨l.val,h⟩ else .header l part

def part : Use → Fin 2
  | .header _ b => b
  | _ => 0

theorem lane (l : Fin 32) (b : Fin 2) : (last l b).lane = l := by
  unfold last; split <;> rfl

variable {U B : Type} {P : Program U B Nat} {X : Execution U Nat}

-- Separately supplied local edges, not the desired inter-CTA RF or
-- the order between reading a slot and overwriting it four hits later.
structure Reader (a : Arena P) (m : Counters a X) where
  load : Nat → Use → U
  hit : ∀ j, j < 128 → ∀ u, P.access (load j u) = .read ∧
    P.address (load j u) = a.loc (data j u.col)
  drain : Nat → U
  exported : ∀ j, j < 128 → ∀ c, X.cause (a.write (put j c)) (drain j)
  publish : ∀ j, j < 128 → P.programOrder (drain j) (a.write (post (j/2)))
  issue : Nat → U
  reserve : ∀ j, 4 ≤ j → j < 128 → P.programOrder (m.poll (j/2)) (issue j)
  overwrite : ∀ j, 4 ≤ j → j < 128 → ∀ c, X.cause (issue j) (a.write (put j c))
  -- Arrival includes the warp transfer; for X it also needs proxy import.
  arrive : ∀ j, j < 128 → ∀ u, X.cause (m.observe (j/2)) (load j u)
  -- The two projections of a 64-bit LDG have the same instruction site.
  header : ∀ j, j < 128 → ∀ k : Fin 4, ∀ b,
    P.programOrder (load j (.header ⟨k.val,by omega⟩ b)) (load j (.idx k))
  pair : ∀ j, j < 128 → ∀ k, P.programOrder (load j (.idx k)) (load j (.wt k))
  tx : Nat → U
  notify : ∀ j, j < 128 → ∀ b, X.cause (load j (.x b)) (tx j)
  resumed : ∀ j, j < 128 → X.cause (tx j) (load j (.idx 0))
  -- PTX full wait and participant handoff to the head publisher.
  wait : Nat → Fin 32 → U
  joinAt : Nat → U
  complete : ∀ j, j < 128 → ∀ l b, P.programOrder (load j (last l b)) (wait j l)
  joined : ∀ j, j < 128 → ∀ l, X.cause (wait j l) (joinAt j)
  submit : ∀ j d, j/2 ≤ d → d < 64 → P.programOrder (joinAt j) (a.write (pay d))

variable {a : Arena P} {m : Counters a X}
namespace Reader
variable (r : Reader a m) (ok : Consistent P X)
include r ok

theorem frontier (j : Nat) (h : j < 128) (u : Use) :
    r.load j u = r.load j (last u.lane (part u)) ∨ X.cause (r.load j u) (r.load j (last u.lane (part u))) := by
  have step (k : Fin 4) := ok.programOrderCausal (r.pair j h k)
  cases u with
  | wt k => left; simp [Use.lane,last]
  | idx k => right; simpa [Use.lane,last] using step k
  | x b =>
    right
    exact ok.causeTrans (r.notify j h b) (ok.causeTrans (r.resumed j h) (step 0))
  | header l b =>
    by_cases small : l.val < 4
    · let k : Fin 4 := ⟨l.val,small⟩
      have eq : last l b = Use.wt k := by unfold last; split <;> first | rfl | contradiction
      simp only [Use.lane,part,eq]
      exact .inr (ok.causeTrans (ok.programOrderCausal (r.header j h k b)) (step k))
    · left; simp [Use.lane,last,small,part]

theorem retire (j : Nat) (hj : j < 128) (u : Use) (d : Nat) (lo : j/2 ≤ d) (hi : d < 64) :
    X.cause (r.load j u) (a.write (pay d)) := by
  have done := ok.causeTrans (ok.programOrderCausal (r.complete j hj u.lane (part u)))
    (ok.causeTrans (r.joined j hj u.lane) (ok.programOrderCausal (r.submit j d lo hi)))
  rcases r.frontier ok j hj u with eq | before
  · exact eq.symm ▸ done
  · exact ok.causeTrans before done

theorem fund (i : Nat) (lo : 4 ≤ i) (hi : i < 128) (c : Col) :
    X.cause (a.write (pay (i/2-2))) (a.write (put i c)) :=
  ok.causeTrans (m.refundAt ok i lo hi).2.2 (ok.causeTrans
    (ok.programOrderCausal (r.reserve i lo hi)) (r.overwrite i lo hi c))

theorem land (j : Nat) (hj : j < 128) (c : Col) :
    X.cause (a.write (put j c)) (m.observe (j/2)) := by
  have edge := (tailSource groups m.sites ok j (by rwa [amount])).2.2
  exact ok.causeTrans (r.exported j hj c) (ok.causeTrans (ok.programOrderCausal (r.publish j hj)) edge)

theorem protect (j i : Nat) (lt : j < i) (same : j%4 = i%4) (hi : i < 128)
    (u : Use) (c : Col) : X.cause (r.load j u) (a.write (put i c)) :=
  ok.causeTrans (r.retire ok j (by omega) u (i/2-2) (by omega) (by omega))
    (r.fund ok i (by omega) hi c)

theorem current (j : Nat) (hj : j < 128) (u : Use) :
    Exact P X (r.load j u) (a.write (put j u.col)) := by
  obtain ⟨rd,eq⟩ := r.hit j hj u
  have addr := eq.trans (a.issued j hj u.col).2.2.symm
  have rf := ok.readsFromUnique rd (ok.causeTrans (r.land ok j hj u.col) (r.arrive j hj u))
    ((a.versions u.col).classify ok j hj addr
      (fun i lt same => ok.causeTrans (r.land ok i (by omega) u.col)
        (ok.causeTrans (ok.programOrderCausal (m.submit i (j/2-2) (by omega) (by omega)))
          (r.fund ok j (by omega) hj u.col)))
      (fun i lt same hi => r.protect ok j i lt same hi u u.col))
  exact ⟨rf,(ok.valueAgreement rd).trans (congrArg P.writeValue rf)⟩

#assert_proof_axioms current
#assert_proof_axioms protect
end Reader
end Image

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
