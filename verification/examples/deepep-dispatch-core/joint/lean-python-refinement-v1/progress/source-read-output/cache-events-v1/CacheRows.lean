import CacheSplit

namespace N9.Handoff.Cache
open JointReceiver
abbrev Stores := List (Nat × Row)

-- The cached kernel does not access the 32-byte top-k suffix.
def extent (cached : Bool) : Nat := if cached then 536 else 568

def observe (cached : Bool) (read : Packet) (b : Nat) :=
  if b < extent cached then read b else 0

def spec (cached : Bool) (src : Source) (rank : Nat) (img : Image) :=
  convert rank (observe cached (encode src img))

theorem ordinary (src : Source) (rank : Nat) (img : Image) :
    spec false src rank img = expected src rank img := by
  have eq : observe false (encode src img) = encode src img := by
    funext i
    simp only [observe,extent,Bool.false_eq_true,↓reduceIte]
    split
    · rfl
    · rename_i hi
      simp [encode,hi,show ¬ i < 528 by omega,show ¬ i < 532 by omega,
        show ¬ i < 536 by omega,show ¬ i < 552 by omega]
  exact (congrArg (convert rank) eq).trans (converted src rank img)

theorem payload (cached : Bool) (src : Source) (rank : Nat) (img : Image)
    (i : Fin 536) (active : i.val < 528) :
    (spec cached src rank img).base i = (src.payload img.source img.token i.val).val := by
  have valid : i.val < extent cached := by unfold extent; split <;> omega
  simp [spec,convert,observe,valid,encode,active]

structure Channel where
  history : List Image
  read : Nat → Packet

def decoded (a : Channel) :=
  a.history.mapIdx fun q img => {img with source := ⟨word (a.read q) 528 % 2,by omega⟩}

def log (w : Split) (c : Fin 2) (a : Channel) := place (w c) (decoded a)

def stores (cached : Bool) (rank : Nat) (w : Split) (c : Fin 2) (a : Channel) : Stores :=
  (log w c a).entries.mapIdx fun q e =>
    (embed w c e.2, convert rank (observe cached (a.read q)))

structure Input (cached : Bool) (src : Source) (w : Want) (a : Channel) : Prop where
  fifo : ∀ s, fromSource s a.history = w s
  reads : ∀ q img, a.history[q]? = some img →
    ∀ b, b < extent cached → a.read q b = encode src img b

variable {cached : Bool} {src : Source} {w : Split} {c : Fin 2} {a : Channel}

theorem logSound (ok : Input cached src (w c) a) :
    (log w c a).Sound (w c) ∧ (log w c a).images = a.history ∧
    (log w c a).entries.length = (orderedOutput (w c)).length := by
  have eq : decoded a = a.history := by
    apply List.ext_getElem?
    intro q
    rw [decoded,List.getElem?_mapIdx]
    cases e : a.history[q]? with
    | none => rfl
    | some img =>
      have m := ok.reads q img e
      have tag : word (a.read q) 528 = img.source.val := by
        rw [← sourceTag src img]
        unfold word
        have : 536 ≤ extent cached := by unfold extent; split <;> omega
        rw [m 528 (by omega),m (528+1) (by omega),m (528+2) (by omega),m (528+3) (by omega)]
      simp [tag,Nat.mod_eq_of_lt img.source.isLt]
  have pref : SourcesPrefix a.history (w c) := by
    intro s
    rw [ok.fifo]; exact List.prefix_refl _
  have h := placement (xs:=a.history) (Book.initial_sound (w c))
    (by simpa [Book.images] using pref)
  have good : (log w c a).Sound (w c) ∧ (log w c a).images = a.history := by
    simpa [log,eq,Book.images] using h
  refine ⟨good.1,good.2,?_⟩
  have total := source_count a.history
  rw [ok.fifo,ok.fifo] at total
  simpa [Book.images,orderedOutput,← total] using congrArg List.length good.2

theorem keys (rank : Nat) :
    (stores cached rank w c a).map Prod.fst =
      ((log w c a).entries.map Prod.snd).map (embed w c) := by
  apply List.ext_getElem?
  intro q
  simp only [stores,List.getElem?_map,List.getElem?_mapIdx]
  cases (log w c a).entries[q]? <;> rfl

theorem membership (ok : Input cached src (w c) a) (rank pos : Nat) (row : Row) :
    (pos,row) ∈ stores cached rank w c a ↔
    ∃ i img, (orderedOutput (w c))[i]? = some img ∧ pos = embed w c i ∧
      row = spec cached src rank img := by
  obtain ⟨sound,images,full⟩ := logSound ok
  have atEntry (q : Nat) (img : Image) (i : Nat)
      (atQ : (log w c a).entries[q]? = some (img,i)) :
      (stores cached rank w c a)[q]? = some (embed w c i,spec cached src rank img) := by
    have idQ : a.history[q]? = some img := by
      rw [← images,Book.images,List.getElem?_map,atQ]; rfl
    have same : observe cached (a.read q) = observe cached (encode src img) := by
      funext b
      unfold observe
      split
      · exact ok.reads _ _ idQ _ ‹_›
      · rfl
    rw [stores,List.getElem?_mapIdx,atQ,same]
    rfl
  constructor
  · intro mem
    obtain ⟨q,atQ⟩ := List.mem_iff_getElem?.mp mem
    cases found : (log w c a).entries[q]? with
    | none => simp [stores,found] at atQ
    | some pair =>
      obtain ⟨img,i⟩ := pair
      rw [atEntry q img i found] at atQ
      cases atQ
      exact ⟨i,img,sound.placed _ (List.mem_of_getElem? found),rfl,rfl⟩
  · rintro ⟨i,img,atI,rfl,rfl⟩
    have bound := (List.getElem?_eq_some_iff.mp atI).choose
    obtain ⟨⟨name,j⟩,mem,rfl⟩ := List.mem_map.mp (Book.covers_complete sound full i bound)
    have placeI := sound.placed _ mem
    rw [placeI] at atI
    cases atI
    obtain ⟨q,h⟩ := List.mem_iff_getElem?.mp mem
    exact List.mem_iff_getElem?.mpr ⟨q,atEntry _ _ _ h⟩

#assert_proof_axioms membership
#assert_proof_axioms ordinary
end N9.Handoff.Cache
