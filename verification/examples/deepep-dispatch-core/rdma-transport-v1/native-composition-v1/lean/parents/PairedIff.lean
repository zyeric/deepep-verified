import SideLift

namespace InFlight.Product
open CommVerify CommVerify.Readers ForwardCredit ForwardCredit.Pipeline
open N9.ForwarderBatch (Source)
variable {n : Nat} {d : Joint.Link n} {p : Policies n} {s t u : Model n}
  {xs ys : List (Record n)} {src : Source} {w : Warp} {i : Nat} {a : Op n}

/-- The intervening global steps may act on either input or any peer.
Only new credit on the *chosen* column is excluded. -/
def May (d : Joint.Link n) (p : Policies n) (s : Model n) (src : Source) (w : Warp) (i : Nat) :=
  ∃ t u ys a, Reuse.Trace (Act d p) s t ys ∧ NoIncrease (column src ys) ∧
    Act d p t a u ∧ joint a src = .land w i

/-- A canonical witness consisting only of zero or more applications,
one sample and the put. Every global step preserves the peer outputs
and leaves the other input idle apart from its global clock. -/
def Quick (d : Joint.Link n) (p : Policies n) (s : Model n) (src : Source) (w : Warp) (i : Nat) :=
  ∃ m v u ys a b pay, Reuse.Trace (Act d p) s m ys ∧ Applied (column src ys) ∧
    ys.length ≤ ((s.input src).issued - (s.input src).applied) / d.chunk ∧
    ((s.input src).issued - (s.input src).applied) / d.chunk ≤ d.cap / d.chunk ∧
    (m.input src).applied = (s.input src).issued ∧
    Act d p m a v ∧ joint a src = .observe w pay ∧
    (v.input src).observed w = (s.input src).issued ∧ Act d p v b u ∧
    joint b src = .land w i ∧ (u.input src).installed i = true ∧
    (∀ f ∈ ys, Private src f) ∧ Private src ⟨m,a,v⟩ ∧ Private src ⟨v,b,u⟩ ∧
    u.output = s.output

theorem Quick.lift (path : Short (d.column src) (s.input src) w i) : Quick d p s src w i := by
  obtain ⟨fs,t,pay,r,z,steps,only,bound,full,paid,load,fresh,put,installed⟩ := path
  have priv (f : Frame n) (mem : f ∈ fs) : LocalOp f.action := by
    obtain ⟨_,op⟩ := only f mem
    rw [op]
    intro _ _ bad
    cases bad
  obtain ⟨m,ys,segment,out,eq,stable,off⟩ :=
    liftSegment (s:=s) (p:=p) steps priv rfl
  obtain ⟨a,v,sample,tag,atV,silent⟩ := side (p:=p) eq load (by intro _ _ bad; cases bad)
  obtain ⟨b,u,land,act,atU,last⟩ := side (p:=p) atV put (by intro _ _ bad; cases bad)
  have size : ys.length = fs.length := by simpa only [column,List.length_map] using congrArg List.length out
  exact ⟨m,v,u,ys,a,b,pay,segment,by rw [out]; exact only,by rw [size]; exact bound,full,
    by rw [eq]; exact paid,sample,tag,by rw [atV]; exact fresh,land,act,
    by rw [atU]; exact installed,off,silent,last,last.2.1.trans (silent.2.1.trans stable)⟩

theorem Quick.may (path : Quick d p s src w i) : May d p s src w i := by
  obtain ⟨m,v,u,ys,a,b,pay,steps,only,_,_,_,sample,tag,_,land,act,_⟩ := path
  refine ⟨v,u,_,b,steps.append sample,?_,land,act⟩
  intro f mem
  rw [column,List.map_append] at mem
  rcases List.mem_append.mp mem with earlier|last
  · exact only.quiet _ earlier
  obtain rfl := List.mem_singleton.mp last
  intro close
  change joint a src = .coord .close at close
  rw [tag] at close
  contradiction

theorem May.localPath (run : Prefix d p s xs) (possible : May d p s src w i) :
    Possible (d.column src) (s.input src) w i := by
  obtain ⟨t,u,ys,a,steps,quiet,land,act⟩ := possible
  obtain ⟨same,col⟩ := split (project run src).1 steps src
  have step := (Joint.split same (forward land)).2 src
  rw [act] at step
  exact ⟨_,_,_,col,quiet,step⟩

theorem boundary (valid : d.Valid) (run : Prefix d p s xs) (within : i < d.total src)
    (hole : (s.input src).installed i = false) (w : Warp) :
    (May d p s src w i ↔ i < (s.input src).issued + d.cap) ∧
    (May d p s src w i ↔ Quick d p s src w i) := by
  have cut := localIff (valid src) (project run src).2.reachable within hole w
  exact ⟨⟨fun may => cut.1.mp (may.localPath run),
    fun h => (Quick.lift (cut.2.mp (cut.1.mpr h))).may⟩,
    ⟨fun may => Quick.lift (cut.2.mp (may.localPath run)),Quick.may⟩⟩

theorem beyond (valid : d.Valid) (run : Prefix d p s xs)
    (more : Reuse.Trace (Act d p) s t ys) (put : Act d p t a u)
    (op : joint a src = .land w i) (low : (s.input src).issued + d.cap ≤ i) :
    let past := column src xs
    let all := past ++ column src ys
    let q := i - d.cap
    ∃ x a b c, Origin (d.column src) all w ((t.input src).cache w) x a b c ∧
      past.length ≤ a.val ∧ q < x.post.head ∧ x.pre.head + d.chunk ≤ x.post.head ∧
      Receipts (d.column src) (s.input src) past.length (all.take a.val) q x.post.head := by
  obtain ⟨same,old⟩ := project run src
  obtain ⟨synced,steps⟩ := split same more src
  have move := (Joint.split synced (forward put)).2 src
  rw [op] at move
  exact requiredGrant (valid src) old steps move low

#assert_proof_axioms boundary
#assert_proof_axioms beyond
#print axioms boundary
end InFlight.Product
