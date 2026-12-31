import ReceiverClosure

/-! A satisfiable instance of the combined contracts. This synthetic,
fully serialized graph uses short batches of one, one release and one
head return per ticket, and a direct async observation. No claim that
this is the actual launch schedule. -/
namespace N9.ReceiverClosure.Example
open CommVerify.EventGraph CommVerify.ProxySnapshot
open N9.ReceiverLanes N9.ReceiverCreditV2

def clock : Timeline where
  limit := 12
  returned n := 0 < n ∧ n ≤ 12
  done q _ := 32*q + 20
  operand q _ := 32*q + 21
  tx q := 32*q + 21
  phase q := q
  waited q := 32*q + 22
  arrive q _ := 32*q + 23
  joined q := 32*q + 24
  request n := 32*n - 6
  source p _ := p-2
  pollDone p := 32*p + 1
  broadcast p := 32*p + 2
  selected b := if b < 3 then none else some b
  compareAt b := 32*b + 3
  entered b := 32*b + 4
  base q := q
  issue q := 32*q + 5

theorem creditValid : Realization clock := by
  refine ⟨⟨?_,?_⟩,?_,by decide⟩
  · constructor <;> intros <;> simp [clock] at * <;> omega
  · intros; simp [clock]
  · constructor
    · intros; simp [clock]
    · intro q le p sel
      simp [clock] at sel le
      obtain ⟨_,rfl⟩ := sel
      constructor <;> intros <;> simp [clock] <;> omega
    · intro q le
      simp [clock] at le
      by_cases z : q < 3
      · simp [Timeline.cached,clock,z]; omega
      · simp [Timeline.cached,clock,z]
        rw [low_word (by intros; omega)]
        omega
    all_goals intros; simp [clock] <;> omega

-- Each ticket gets 20000 event IDs. [0,576) are the byte writes,
-- 576 the release, 577..608 the polls. Generic and async byte reads
-- use [620,18796), with unused positions denoting extra observer reads.
def idAt (q k : Nat) := 20000*q + k
def gen (e : Nat) := e / 20000
def pos (e : Nat) := e % 20000
def W (e : Nat) := gen e < 12 ∧ pos e ≤ 576
def R (e : Nat) := gen e < 12 ∧ (577 ≤ pos e ∧ pos e ≤ 608 ∨ 620 ≤ pos e ∧ pos e < 18796)
def source (e : Nat) :=
  if pos e < 620 then 576 else (pos e - 620) % 568
def key (e : Nat) := if pos e ≤ 576 then pos e else source e
def slot (e : Nat) : Addr :=
  if key e = 576 then (1,0) else (0,576*(gen e % 4)+key e)
def access (e : Nat) : Access :=
  if gen e < 12 ∧ pos e ≤ 576 then .write else
  if gen e < 12 ∧ (577 ≤ pos e ∧ pos e ≤ 608 ∨ 620 ≤ pos e ∧ pos e < 18796)
  then .read else .other
def value (e : Nat) := if pos e = 576 then gen e + 1 else gen e
def rf (e : Nat) := idAt (gen e) (source e)
def co (a b : Nat) := W a ∧ W b ∧ slot a = slot b ∧ a < b

def program : Graph where
  access := access
  address := slot
  writeValue := value
  programOrder a b := a < b ∧ (W a ↔ W b)
  release e := pos e = 576
  acquire e := 577 ≤ pos e ∧ pos e ≤ 608
  scopeCompatible _ _ := True
  initializes _ := False

def obs : Observation where
  readsFrom := rf
  readValue e := value (rf e)
  coherence := co
  cause a b := a < b

@[simp] theorem write_iff (z) : program.access z = .write ↔ W z := by
  simp only [program,access,W]
  split <;> simp [*]
  split <;> simp

@[simp] theorem read_iff (z) : program.access z = .read ↔ R z := by
  simp only [program,access,R]
  split
  · rename_i h
    simp; omega
  · split <;> simp [*]

theorem id_gen {k : Nat} (q : Nat) (ok : k < 20000) : gen (idAt q k) = q := by
  unfold gen idAt; omega

theorem id_pos {k : Nat} (q : Nat) (ok : k < 20000) : pos (idAt q k) = k := by
  unfold pos idAt; omega

theorem decompose (e) : e = idAt (gen e) (pos e) := by unfold idAt gen pos; omega

theorem atRead {r : Nat} (h : R r) :
    W (rf r) ∧ slot (rf r) = slot r ∧ rf r < r ∧ gen (rf r) = gen r := by
  obtain ⟨bound,rd⟩ := h
  have small : source r ≤ 576 := by unfold source; split <;> omega
  have eq := id_gen (gen r) (show source r < 20000 by omega)
  have idx := id_pos (gen r) (show source r < 20000 by omega)
  have lt : rf r < r := by
    have d := decompose r
    unfold rf idAt
    unfold idAt at d
    omega
  refine ⟨⟨eq.symm ▸ bound,idx.symm ▸ small⟩,?_,lt,eq⟩
  simp only [slot,key,rf,eq,idx,ite_eq_left small,ite_eq_right (show ¬ pos r ≤ 576 by omega)]

theorem co_order {a b} (c : co a b) : gen a < gen b := by
  obtain ⟨wa,wb,addr,before⟩ := c
  have ne : gen a ≠ gen b := by
    intro same
    have ea := decompose a
    have eb := decompose b
    simp only [slot,key,ite_eq_left wa.2,ite_eq_left wb.2,same] at addr
    rw [same] at ea
    split at addr <;> split at addr <;> simp at addr <;> unfold idAt at ea eb <;> omega
  unfold gen at *
  omega

theorem ok : Consistent program obs := by
  constructor
  · intro r h; exact (write_iff _).mpr (atRead ((read_iff _).mp h)).1
  · intro r h; exact (atRead ((read_iff _).mp h)).2.1
  · intros; rfl
  · intro a b h; exact h.1
  · intro r h _ _ _; exact (atRead ((read_iff _).mp h)).2.2.1
  · exact Nat.lt_trans
  · exact Nat.lt_irrefl
  · intro a b h
    exact ⟨(write_iff a).mpr h.1,(write_iff b).mpr h.2.1,h.2.2.1⟩
  · intro a b c ab bc
    exact ⟨ab.1,bc.2.1,ab.2.2.1.trans bc.2.2.1,Nat.lt_trans ab.2.2.2 bc.2.2.2⟩
  · exact fun a h => Nat.lt_irrefl a h.2.2.2
  · intro a b wa wb same ne
    rw [write_iff] at wa wb
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact .inl ⟨wa,wb,same,lt⟩
    · exact .inr ⟨wb,wa,same.symm,gt⟩
  · intro a b wa wb same lt
    exact ⟨(write_iff _).mp wa,(write_iff _).mp wb,same,lt⟩
  · intro a b _ _ _ init; exact False.elim init
  · intro a b lt comm
    cases comm with
    | readsFrom rd =>
      exact Nat.lt_asymm lt (atRead ((read_iff _).mp rd)).2.2.1
    | fromRead rd c =>
      have ord := co_order c
      change gen (rf b) < gen a at ord
      rw [(atRead ((read_iff _).mp rd)).2.2.2] at ord
      change a < b at lt
      unfold gen at ord
      omega

def ticket (q : Nat) : Ticket where
  q := q
  batchFirst := q
  write b := idAt q b.val
  read l b := idAt q (620 + 568*l.val + b.val)
  poll l := idAt q (577+l.val)
  issue := idAt q 609
  post := idAt q 610
  previous := idAt q 611

def demo : Run where
  t := clock
  used := 12
  buffer := 0
  event := ticket
  put q i := idAt q i.val
  value q _ := q
  pub q := ⟨32*q+6,32*q+7,32*q+8,32*q+10,32*q+12,32*q+18,0,
            fun _ => ⟨32*q+7,32*q+9,true,0⟩⟩
  first q := idAt q 576
  flag e := 32*(gen e)+10
  delivered e := 32*(gen e)+9
  lookup q _ := ⟨32*q+12,32*q+15,32*q+18,32*q+17,false⟩

theorem writeAt (q : Nat) (i : RecordByte) :
    slot (idAt q i.val) = (0,packed q i) ∧ value (idAt q i.val) = q := by
  have bound : i.val < 20000 := by omega
  simp [slot,key,value,packed,id_pos q bound,id_gen q bound,show i.val ≤ 576 by omega,
        show i.val ≠ 576 by omega]

theorem readAt (q : Nat) (l : Lane) (b : ReceiverLanes.Byte) :
    rf ((ticket q).read l b) = idAt q b.val := by
  have lo : 620 ≤ 620 + 568*l.val + b.val := by omega
  have hi : 620 + 568*l.val + b.val < 20000 := by omega
  simp only [ticket,rf,source,id_pos q hi,id_gen q hi,ite_eq_right (Nat.not_lt.mpr lo)]
  apply congrArg (idAt q)
  omega

theorem dataRead {q : Nat} (h : q < 12) (l : Lane) (b : ReceiverLanes.Byte) :
    program.access ((ticket q).read l b) = .read := by
  have hi : 620 + 568*l.val + b.val < 20000 := by omega
  rw [read_iff]
  simp only [R,ticket,id_pos q hi,id_gen q hi]
  omega

theorem pollAt (q : Nat) (l : Lane) :
    obs.readValue ((ticket q).poll l) = q+1 ∧
    program.address ((ticket q).poll l) = (1,0) := by
  have hi : 577+l.val < 20000 := by omega
  simp [program,obs,ticket,value,rf,slot,key,source,id_gen q hi,id_pos q hi,
    show 577+l.val < 620 by omega,show ¬ 577+l.val ≤ 576 by omega,
    id_gen q (show 576 < 20000 by decide), id_pos q (show 576 < 20000 by decide)]

theorem layout : Layout program demo := by
  constructor
  · exact Nat.le_refl _
  · intros; rfl
  · intro q h i
    change q < 12 at h
    have hi : i.val < 20000 := by omega
    exact ⟨(write_iff _).mpr (by simp only [demo,W,id_gen q hi,id_pos q hi]; omega),
      fun n => n,(writeAt q i).1,(writeAt q i).2,by change q < 256; omega⟩
  · intros; rfl
  · intro q h l b _
    have r := ok.rfSameAddress (dataRead (q:=q) h l b)
    rw [show obs.readsFrom ((ticket q).read l b) = _ from readAt q l b] at r
    exact r.symm.trans (writeAt q (widen b)).1
  · intro z w addr _
    obtain ⟨h,u⟩ := (write_iff z).mp w
    have lt : pos z < 576 := by
      apply Nat.lt_of_not_ge
      intro bad
      have v : pos z = 576 := by omega
      simp [program,slot,key,v,demo] at addr
    exact .inr ⟨gen z,h,⟨pos z,lt⟩,decompose z⟩

theorem control (q : Nat) (hq : q < 12) : Control program obs (ticket q) := by
  constructor
  · exact Nat.le_refl _
  · rw [(pollAt q 0).1]; exact Nat.lt_succ_self _
  · intro l
    have hi : 577+l.val < 20000 := by omega
    rw [read_iff]
    simp only [R,ticket,id_pos q hi,id_gen q hi]
    omega
  · exact fun l => (pollAt q l).2.trans (pollAt q 0).2.symm
  · intro l
    have hi : 577+l.val < 20000 := by omega
    simp only [program,ticket,id_pos q hi]; omega
  · intros; trivial
  · simp only [program,ticket,W,pos,gen,idAt]; omega
  · intro l b _ _
    have u : 577 + l.val < 20000 := by omega
    have v : 620 + 568*l.val + b.val < 20000 := by omega
    simp only [program,ticket,W,id_pos q u,id_pos q v]
    unfold idAt; omega
  · simp only [program,ticket,W,pos,gen,idAt]; omega
  · intro l b _ _
    change idAt q 610 < idAt q (620 + 568*l.val + b.val)
    unfold idAt; omega
  · intro h; exact False.elim (Nat.lt_irrefl _ h)
  · intro h; exact False.elim (Nat.lt_irrefl _ h)
  · exact fun l b _ => dataRead hq l b

theorem pub (q : Nat) (hq : q < 12) : Release program obs demo q := by
  constructor
  · simp [demo,HopperRelease.Publication.basic] <;> omega
  · simp [demo,HopperRelease.Publication.fenceLaw]
  · simp [demo,HopperRelease.Publication.participates]
  · intro b
    simp [demo,ticket,id_gen q (show b.val < 20000 by omega)]
  · simp [demo,id_gen q (show 576 < 20000 by decide)]
  · intro b _
    change idAt q b.val < idAt q 576
    unfold idAt; omega
  · intro s w loc gt
    have sw := (write_iff _).mp w
    have addr : slot s = (1,0) := loc.trans (pollAt q 0).2
    have idx : pos s = 576 := by
      simp only [slot,key,ite_eq_left sw.2] at addr
      split at addr <;> simp_all
    simp only [program,value,idx,ite_true] at gt
    refine ⟨idx,?_⟩
    have fw : W (idAt q 576) := by
      simp [W,id_gen q (show 576 < 20000 by decide),id_pos q (show 576 < 20000 by decide),hq]
    have eq := decompose s
    rw [idx] at eq
    change s = idAt q 576 ∨ idAt q 576 < s ∧ (W (idAt q 576) ↔ W s)
    simp only [sw,fw,iff_self,and_true]
    unfold idAt at *
    omega

theorem exampleRealized : Realized program obs demo := by
  refine ⟨ok,layout,creditValid,control,pub,?_,?_,?_⟩
  · intro q _
    constructor
    · intros; rfl
    · intros; simp [Lookup.wellFormed,demo] <;> omega
    · intros; simp [demo,clock]
    · intro b _ z c
      change co (rf ((ticket q).read 0 b)) z at c
      rw [readAt] at c
      have v := co_order c
      rw [id_gen q (by omega)] at v
      change 32*q+17 < 32 * gen z + 9
      omega
  · intro q _ l b _ j _ i seen
    change rf ((ticket q).read l b) = idAt j i.val at seen
    rw [readAt] at seen
    have eq := congrArg gen seen
    rw [id_gen q (by omega),id_gen j (by omega)] at eq
    change 32 * j + 5 ≤ 32 * q + 20
    omega
  · intro a j wa wj i addr le
    have low : i.val < 20000 := by omega
    change 32 * gen (idAt a i.val) + 9 < 32 * j + 5 at le
    rw [id_gen a low] at le
    exact ⟨(write_iff _).mp (layout.writer a wa i).1,
      (write_iff _).mp (layout.writer j wj i).1,addr,
      by change idAt a i.val < idAt j i.val; unfold idAt; omega⟩

theorem twelve : ∀ q, q < 12 → Correct obs demo q := by
  apply original_under_conditions exampleRealized
  · intro q _ _ l _
    change q < obs.readValue ((ticket q).poll l)
    rw [(pollAt q l).1]
    omega
  · intros; rfl

theorem nonempty :
    ∃ p x d, Realized p x d ∧ d.used = 12 ∧
      (∀ q, q < d.used → AllCovered x (d.event q)) ∧
      (∀ q, q < d.used → Adequate d q) ∧
      (∀ q, q < d.used → Correct x d q) := by
  refine ⟨program,obs,demo,exampleRealized,rfl,?_,?_,twelve⟩
  · intro q _ _ l _
    change q < obs.readValue ((ticket q).poll l)
    rw [(pollAt q l).1]; omega
  · intro q _ b _
    change 32*q+10 ≤ 32*q+17
    omega

#assert_proof_axioms exampleRealized
#assert_proof_axioms twelve
#assert_proof_axioms nonempty
end N9.ReceiverClosure.Example
