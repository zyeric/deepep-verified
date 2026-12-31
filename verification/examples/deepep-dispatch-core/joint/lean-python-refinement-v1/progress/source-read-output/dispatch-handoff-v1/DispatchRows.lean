import DispatchWire

namespace N9.Handoff
open JointReceiver
open N9.ReceiverClosure N9.Reference N9.Batching

abbrev Want := Fin 2 → List Image

-- The selector order can interleave the two domains arbitrarily. In
-- the ghost log the only field used for addressing is the observed tag.
def route (x : Observation) (d : Run) (images : List Image) :=
  images.mapIdx fun q img => {img with source := ⟨word (packet x d q) 528 % 2, by omega⟩}

def place (w : Want) (xs : List Image) (b : Book := {}) :=
  xs.foldl (fun prev img => prev.note w .good img) b

theorem placement {w : Want} {xs : List Image} {b : Book} (safe : b.Sound w)
    (pref : SourcesPrefix (b.images ++ xs) w) :
    (place w xs b).Sound w ∧ (place w xs b).images = b.images ++ xs := by
  induction xs generalizing b with
  | nil => exact ⟨safe,by simp [place]⟩
  | cons img rest ih =>
    have first : b.images ++ [img] <+: b.images ++ img :: rest := ⟨rest,by simp⟩
    have step := Book.note_sound safe (sourcesPrefix_pre first pref)
    have next : (b.note w .good img).images ++ rest = b.images ++ img :: rest := by
      rw [Book.note_images]; simp
    exact ⟨(ih step (next.symm ▸ pref)).1,(ih step (next.symm ▸ pref)).2.trans next⟩

def book (w : Want) (x : Observation) (d : Run) (images : List Image) :=
  place w (route x d images)

-- Row addresses come from the two lane-local counters. Payload and
-- indices come from the ticket's observed bytes, not from the log.
def writes (rank : Nat) (x : Observation) (d : Run) (log : Book) : List (Nat × Row) :=
  log.entries.mapIdx fun q entry => (entry.2, convert rank (packet x d q))

def CorrectRows (src : Source) (rank : Nat) (w : Want) (xs : List (Nat × Row)) : Prop :=
  (xs.map Prod.fst).Nodup ∧
  (∀ addr row, (addr,row) ∈ xs → ∃ img, (orderedOutput w)[addr]? = some img ∧
    row = expected src rank img) ∧
  (xs.length = (orderedOutput w).length →
    ∀ addr img, (orderedOutput w)[addr]? = some img → (addr,expected src rank img) ∈ xs)

theorem placeValues {src : Source} {d : Run} {x : Observation} {images : List Image}
    {w : Want} (rank : Nat) (ok : ∀ q, q < d.used → Correct x d q)
    (supply : Supplied src d images) (size : images.length = d.used)
    (pref : SourcesPrefix images w) :
    let out := writes rank x d (book w x d images)
    out.length = d.used ∧ CorrectRows src rank w out := by
  have identity : route x d images = images := by
    apply List.ext_getElem?; intro q
    rw [route,List.getElem?_mapIdx]
    cases e : images[q]? with
    | none => rfl
    | some img =>
      have tag := (capture ok supply size e).1
      simp [tag,sourceTag, Nat.mod_eq_of_lt img.source.isLt]
  let log := book w x d images
  have good : log.Sound w ∧ log.images = images := by
    have sound := placement (xs:=images) (Book.initial_sound w)
      (by simpa [Book.images] using pref)
    simpa [log,book,identity,Book.images] using sound
  have len : log.entries.length = d.used := by
    simpa [Book.images] using (congrArg List.length good.2).trans size
  have addresses : (writes rank x d log).map Prod.fst = log.entries.map Prod.snd := by
    apply List.ext_getElem?; intro q
    simp only [writes,List.getElem?_map,List.getElem?_mapIdx]
    cases log.entries[q]? <;> rfl
  have atTicket : ∀ (q : Nat) img addr, log.entries[q]? = some (img,addr) →
      (writes rank x d log)[q]? = some (addr,expected src rank img) := by
    intro q img addr entry
    have found : images[q]? = some img := by
      rw [← good.2,Book.images,List.getElem?_map,entry]; rfl
    rw [writes,List.getElem?_mapIdx,entry,(capture ok supply size found).1,converted]
    rfl
  change (writes rank x d log).length = d.used ∧ CorrectRows src rank w (writes rank x d log)
  refine ⟨by simp [writes,len],?_,?_,?_⟩
  · rw [addresses]; exact good.1.unique
  · intro addr row inside
    obtain ⟨q,seen⟩ := List.mem_iff_getElem?.mp inside
    cases found : log.entries[q]? with
    | none => simp [writes,found] at seen
    | some pair =>
      obtain ⟨img,pos⟩ := pair
      rw [atTicket q img pos found] at seen
      cases seen
      exact ⟨img,good.1.placed _ (List.mem_of_getElem? found),rfl⟩
  · intro full addr img atRow
    have bound := (List.getElem?_eq_some_iff.mp atRow).choose
    have mem := Book.covers_complete good.1 (by simpa [writes] using full) addr bound
    obtain ⟨⟨name,pos⟩,entry,rfl⟩ := List.mem_map.mp mem
    have eq := good.1.placed _ entry
    rw [eq] at atRow
    cases atRow
    obtain ⟨q,atQ⟩ := List.mem_iff_getElem?.mp entry
    exact List.mem_iff_getElem?.mpr ⟨q,atTicket _ _ _ atQ⟩

#assert_proof_axioms placeValues
end N9.Handoff
