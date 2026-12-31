import SiteData
set_option maxRecDepth 4096

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Example
open Image

-- A projection of the single selected FIFO. Unused queue descriptors
-- map to a non-write. The classifier is needed only for active writes.
def emit : Transfer → E
  | .tile r c s j b => if r = 15 ∧ c = 0 ∧ s = 0 then .put j b else .issue 128
  | .counter r c s true b => if r = 15 ∧ c = 0 ∧ s = 0 then .signal b else .issue 128
  | .counter r c s false b => if r = 8 ∧ c = 0 ∧ s = 7 then .ack b else .issue 128
  | .prefixWord .. => .issue 128

variable (x : Body)

def arenas : Arena (p x) where
  loc := id
  separate _ _ _ _ _ _ eq := eq
  write := emit
  writers := by
    intro w wr
    rcases writes wr with ⟨_,rfl⟩|⟨j,c,h,rfl⟩|⟨i,h,rfl⟩|⟨i,h,rfl⟩
    · exact .inl trivial
    · exact .inr (.inr ⟨put j c,h,rfl,rfl⟩)
    · exact .inr (.inr ⟨post i,h,rfl,rfl⟩)
    · exact .inr (.inr ⟨pay i,h,rfl,rfl⟩)
  cleared := by intro w _ init _; cases w <;> first | rfl | contradiction
  issued j h c := by
    change access (.put j c) = .write ∧ _
    exact ⟨by simp [access,h],id,rfl⟩

def counters : Counters (arenas x) (run x) where
  observe := E.observe
  poll := E.poll
  postAt k h := ⟨show access (.signal k) = .write by simp [access,h],id,rfl⟩
  payAt k h := ⟨show access (.ack k) = .write by simp [access,h],id,rfl⟩
  terminal := Nat.lt_irrefl _
  producer _ _ := ⟨rfl,trivial⟩
  consumer _ _ := ⟨rfl,id⟩
  observed j h := (sites x (countersFit x)).observed j h
  sampled j lo h := (sites x (countersFit x)).sampled j lo h
  ordered _ _ lt _ := .signals lt
  submit _ _ le _ := .releaseAt le
  scope := by intros;trivial
  reverse := by intros;trivial

def receiver : Image.Reader (arenas x) (counters x) where
  load := E.read
  hit j h u := ⟨by simp [p,access,h],rfl⟩
  drain := E.drain
  exported := (edges x).flush
  publish j _ := .publish j
  issue := E.issue
  reserve j _ _ := .reserve j
  overwrite j _ _ c := by
    change stamp (.issue j) < stamp (.put j c)
    simp [stamp]
  arrive j h u := (consistent x).causeTrans ((edges x).see j h) ((edges x).start j h u)
  header j _ k b := .metadata j k b
  pair j _ k := .weight j k
  tx := E.tx
  notify j _ b := by simp [run,stamp,delta]
  resumed j _ := by simp [run,stamp,delta]
  wait := E.wait
  joinAt := E.joinAt
  complete j _ l b := by
    change PO (.read j (Image.last l b)) (.wait j l)
    unfold Image.last
    split
    · exact .finishPair _ _
    · exact .finishHeader _ _ _
  joined := (edges x).cross
  submit _ _ le _ := .doneAt le

#assert_proof_axioms receiver
end Example
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
