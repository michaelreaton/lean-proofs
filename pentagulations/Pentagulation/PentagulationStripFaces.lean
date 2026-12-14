import Pentagulation.PentagulationStripChart
import Pentagulation.PentagulationStripSew

/-!
# Face cycles at a three-edge join

At each socket the three incident faces start at the three outgoing darts.
Deleting the socket opens those faces into paths. The join concatenates
corresponding paths, while leaving every face away from either socket intact.
-/

namespace Pentagulation.Strip

open Function

/-- A face book with the three socket faces marked at their socket corners. -/
structure SocketFaces {V D : Type} {R : Ribbon V D} (s : Socket R) (F : Type) where
  book : Faces R (Fin 3 ⊕ F)
  front : ∀ i, (book.word (.inl i)).head? = some (s.port i)
  spin : ∀ i, R.rotate (s.port (finRotate 3 i)) = s.port i

namespace SocketFaces

variable {V D W E F H : Type} {R : Ribbon V D} {T : Ribbon W E}
variable {s : Socket R} {t : Socket T}

/-- Normalize the starting dart of each of the specified socket faces. -/
noncomputable def normalize (B : Faces R (Fin 3 ⊕ F))
    (mem : ∀ i, s.port i ∈ B.word (.inl i))
    (spin : ∀ i, R.rotate (s.port (finRotate 3 i)) = s.port i) :
    { C : SocketFaces s F // ∀ f, (C.book.word f).length = (B.word f).length } := by
  classical
  let h (i : Fin 3) := (B.follows (.inl i)).start_at (mem i)
  let word : Fin 3 ⊕ F → List D
    | .inl i => s.port i :: (h i).choose
    | .inr f => B.word (.inr f)
  have perm : ∀ f, (word f).Perm (B.word f) := by
    rintro (i | f)
    · exact (h i).choose_spec.1
    · exact List.Perm.refl _
  have follows : ∀ f, Follows R.step (word f) := by
    rintro (i | f)
    · exact (h i).choose_spec.2
    · exact B.follows _
  exact ⟨⟨B.permute word perm follows, fun _ => rfl, spin⟩, fun f => (perm f).length_eq⟩

variable (A : SocketFaces s F) (B : SocketFaces t H)

private theorem word_eq (i : Fin 3) :
    A.book.word (.inl i) = s.port i :: (A.book.word (.inl i)).tail := by
  have h := A.front i
  exact (List.cons_head?_tail (by simp [h])).symm

private theorem mem_body_live {i : Fin 3} {d : D}
    (hd : d ∈ (A.book.word (.inl i)).tail) : R.tail d ≠ s.vertex := by
  have h := A.book.simple (.inl i)
  rw [A.word_eq i] at h
  exact fun he => (List.nodup_cons.mp h).1 (by
    rw [s.port_tail i, ← he]
    exact List.mem_map_of_mem hd)

private theorem mem_other_live {f : F} {d : D}
    (hd : d ∈ A.book.word (.inr f)) : R.tail d ≠ s.vertex := by
  intro h
  obtain ⟨i, rfl⟩ := s.complete d h
  have hi : s.port i ∈ A.book.word (.inl i) := by rw [A.word_eq i]; simp
  have hbad := (A.book.cover _).unique hi hd
  contradiction

private def trim (l : List D) (h : ∀ d ∈ l, R.tail d ≠ s.vertex) : List s.LiveDart :=
  l.pmap Subtype.mk h

@[simp] private theorem trim_val (l : List D) (h : ∀ d ∈ l, R.tail d ≠ s.vertex) :
    (trim l h).map Subtype.val = l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [trim, List.pmap_cons, List.map_cons]
    congr 1
    exact ih _

@[simp] private theorem trim_mem (l : List D) (h : ∀ d ∈ l, R.tail d ≠ s.vertex)
    (d : s.LiveDart) : d ∈ trim l h ↔ d.val ∈ l := by
  constructor
  · intro hd
    have hv := List.mem_map_of_mem (f := Subtype.val) hd
    rwa [trim_val] at hv
  · intro hd
    have hv : d.val ∈ (trim l h).map Subtype.val := by rwa [trim_val]
    obtain ⟨e, he, eq⟩ := List.mem_map.mp hv
    exact Subtype.ext eq ▸ he

/-- The retained part of a socket face in its original order. -/
def body (i : Fin 3) : List s.LiveDart :=
  trim (A.book.word (.inl i)).tail fun _ => A.mem_body_live

/-- A face disjoint from the socket. -/
def other (f : F) : List s.LiveDart := trim (A.book.word (.inr f)) fun _ => A.mem_other_live

@[simp] theorem body_length (i : Fin 3) :
    (A.body i).length = (A.book.word (.inl i)).length - 1 := by simp [body, trim]

@[simp] theorem other_length (f : F) :
    (A.other f).length = (A.book.word (.inr f)).length := by simp [other, trim]

theorem mem_body (d : s.LiveDart) (i : Fin 3) :
    d ∈ A.body i ↔ d.val ∈ A.book.word (.inl i) := by
  rw [body, trim_mem, A.word_eq i]
  simp only [List.tail_cons, List.mem_cons]
  exact ⟨Or.inr, fun h => h.resolve_left (fun eq => d.property (eq ▸ s.port_tail i))⟩

theorem mem_other (d : s.LiveDart) (f : F) :
    d ∈ A.other f ↔ d.val ∈ A.book.word (.inr f) := trim_mem _ _ _

private theorem body_ne_nil (i : Fin 3) :
    (A.book.word (.inl i)).tail ≠ [] := by
  intro h
  have hc := A.book.follows (.inl i)
  have he : A.book.word (.inl i) = [s.port i] := (A.word_eq i).trans (congrArg _ h)
  rw [he] at hc
  have hs := hc.2 _ _ rfl rfl
  exact R.loopless _ ((congrArg R.tail hs).symm.trans (R.tail_step _))

theorem body_first (i : Fin 3) : (A.body i).head? = some (s.turn (s.mate i)) := by
  obtain ⟨a, l, he⟩ := List.exists_cons_of_ne_nil (A.body_ne_nil i)
  have hc := (A.book.follows (.inl i)).1
  rw [A.word_eq i, he] at hc
  have hr : R.step (s.port i) = a := (List.isChain_cons_cons.mp hc).1
  apply Option.map_injective (f := fun a : s.LiveDart => a.val) Subtype.val_injective
  simp only [← List.head?_map, body, trim_val, he, List.head?_cons, Option.map_some]
  exact congrArg some hr.symm

theorem body_last (i : Fin 3) : (A.body i).getLast? = some (s.mate (finRotate 3 i)) := by
  cases h : (A.body i).getLast? with
  | none =>
    have hnil := List.getLast?_eq_none_iff.mp h
    have hv := congrArg (List.map Subtype.val) hnil
    simp only [body, trim_val, List.map_nil] at hv
    exact False.elim (A.body_ne_nil i hv)
  | some a =>
    congr 1
    apply Subtype.ext
    apply R.step_injective
    change R.step a.val = R.step (R.rev (s.port (finRotate 3 i)))
    rw [Ribbon.step_rev, A.spin]
    apply (A.book.follows (.inl i)).2 a _ _ (A.front i)
    have h' := congrArg (Option.map Subtype.val) h
    rw [← List.getLast?_map] at h'
    simp only [body, trim_val, Option.map_some] at h'
    rw [A.word_eq i, List.getLast?_cons_of_ne_nil (A.body_ne_nil i)]
    exact h'

private theorem trim_chain (l : List D) (h : ∀ d ∈ l, R.tail d ≠ s.vertex)
    (hc : l.IsChain fun a b => R.step a = b) :
    (trim l h).IsChain (fun a b => R.step a.val = b.val) :=
  List.isChain_pmap_of_isChain (f := Subtype.mk) (fun _ _ _ _ e => e) hc h

private theorem body_chain (i : Fin 3) :
    (A.body i).IsChain (fun a b => R.step a.val = b.val) :=
  trim_chain _ _ (A.book.follows (.inl i)).1.tail

private theorem other_chain (f : F) :
    (A.other f).IsChain (fun a b => R.step a.val = b.val) :=
  trim_chain _ _ (A.book.follows (.inr f)).1

private theorem other_close (f : F) (a b : s.LiveDart)
    (ha : (A.other f).getLast? = some a) (hb : (A.other f).head? = some b) :
    R.step a.val = b.val := by
  apply (A.book.follows (.inr f)).2
  · have h := congrArg (Option.map Subtype.val) ha
    rwa [← List.getLast?_map, other, trim_val] at h
  · have h := congrArg (Option.map Subtype.val) hb
    rwa [← List.head?_map, other, trim_val] at h

/-- The two shorter faces at one socket meet the longer and shorter faces,
respectively, at the other socket. -/
def facePair : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- The seams match the oriented socket cycles in opposite directions. -/
def portPair : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private theorem portPair_next (i : Fin 3) : portPair (finRotate 3 i) = facePair i := by
  revert i
  decide +kernel

private theorem portPair_symm_next (i : Fin 3) :
    portPair.symm (finRotate 3 (facePair i)) = i := by
  revert i
  decide +kernel

abbrev Joined := Fin 3 ⊕ (F ⊕ H)

def joinWord : Joined (F := F) (H := H) → List (s.LiveDart ⊕ t.LiveDart)
  | .inl i => (A.body i).map Sum.inl ++ (B.body (facePair i)).map Sum.inr
  | .inr (.inl f) => (A.other f).map Sum.inl
  | .inr (.inr f) => (B.other f).map Sum.inr

private theorem join_step_left {a b : s.LiveDart} (h : R.step a.val = b.val) :
    (s.sew t portPair).step (.inl a) = .inl b := by
  have hl : R.tail (R.rev a.val) ≠ s.vertex := by
    rw [← R.tail_step, h]
    exact b.property
  rw [s.sew_step_left t portPair a hl]
  exact congrArg Sum.inl (Subtype.ext h)

private theorem join_step_right {a b : t.LiveDart} (h : T.step a.val = b.val) :
    (s.sew t portPair).step (.inr a) = .inr b := by
  have hl : T.tail (T.rev a.val) ≠ t.vertex := by
    rw [← T.tail_step, h]
    exact b.property
  rw [s.sew_step_right t portPair a hl]
  exact congrArg Sum.inr (Subtype.ext h)

private theorem join_follows (f : Joined (F := F) (H := H)) :
    Follows (s.sew t portPair).step (A.joinWord B f) := by
  rcases f with i | (f | f)
  · have hf₁ : ((A.body i).map (Sum.inl (β := t.LiveDart))).head? =
          some (.inl (s.turn (s.mate i))) := by simp [A.body_first]
    have he₁ : ((A.body i).map (Sum.inl (β := t.LiveDart))).getLast? =
          some (.inl (s.mate (finRotate 3 i))) := by simp [A.body_last]
    have hf₂ : ((B.body (facePair i)).map (Sum.inr (α := s.LiveDart))).head? =
          some (.inr (t.turn (t.mate (facePair i)))) := by simp [B.body_first]
    have he₂ : ((B.body (facePair i)).map (Sum.inr (α := s.LiveDart))).getLast? =
          some (.inr (t.mate (finRotate 3 (facePair i)))) := by simp [B.body_last]
    have hn₁ : (A.body i).map (Sum.inl (β := t.LiveDart)) ≠ [] := by
      intro h; rw [h] at hf₁; contradiction
    have hn₂ : (B.body (facePair i)).map (Sum.inr (α := s.LiveDart)) ≠ [] := by
      intro h; rw [h] at hf₂; contradiction
    refine ⟨List.isChain_append.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_map]
      exact (A.body_chain i).imp fun _ _ => join_step_left
    · rw [List.isChain_map]
      exact (B.body_chain (facePair i)).imp fun _ _ => join_step_right
    · simp [-finRotate_apply, he₁, hf₂, portPair_next]
    · intro a b ha hb
      change (_ ++ _ : List (s.LiveDart ⊕ t.LiveDart)).getLast? = _ at ha
      change (_ ++ _ : List (s.LiveDart ⊕ t.LiveDart)).head? = _ at hb
      rw [List.getLast?_append_of_ne_nil _ hn₂, he₂] at ha
      rw [List.head?_append_of_ne_nil _ hn₁, hf₁] at hb
      rw [← Option.some.inj ha, ← Option.some.inj hb]
      simp [-finRotate_apply, portPair_symm_next]
  · refine ⟨?_, ?_⟩
    · rw [joinWord, List.isChain_map]
      exact (A.other_chain f).imp fun _ _ => join_step_left
    · simp only [joinWord, List.getLast?_map, List.head?_map]
      intro a b ha hb
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact join_step_left (A.other_close f x y hx hy)
  · refine ⟨?_, ?_⟩
    · rw [joinWord, List.isChain_map]
      exact (B.other_chain f).imp fun _ _ => join_step_right
    · simp only [joinWord, List.getLast?_map, List.head?_map]
      intro a b ha hb
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact join_step_right (B.other_close f x y hx hy)

private theorem trim_simple (l : List D) (h : ∀ d ∈ l, R.tail d ≠ s.vertex)
    (hs : (l.map R.tail).Nodup) : ((trim l h).map s.tail).Nodup := by
  apply List.Nodup.of_map Subtype.val
  rw [List.map_map]
  change ((trim l h).map (R.tail ∘ Subtype.val)).Nodup
  rwa [← List.map_map, trim_val]

private theorem body_simple (i : Fin 3) : ((A.body i).map s.tail).Nodup := by
  apply trim_simple
  have h := A.book.simple (.inl i)
  rw [A.word_eq i, List.map_cons] at h
  exact (List.nodup_cons.mp h).2

private theorem join_simple (f : Joined (F := F) (H := H)) :
    ((A.joinWord B f).map (s.sew t portPair).tail).Nodup := by
  have lmap (l : List s.LiveDart) : (l.map Sum.inl).map (s.sew t portPair).tail =
      (l.map s.tail).map Sum.inl := by simp only [List.map_map]; rfl
  have rmap (l : List t.LiveDart) : (l.map Sum.inr).map (s.sew t portPair).tail =
      (l.map t.tail).map Sum.inr := by simp only [List.map_map]; rfl
  rcases f with i | (f | f)
  · simp only [joinWord, List.map_append, lmap, rmap]
    refine List.nodup_append.mpr ⟨(A.body_simple i).map Sum.inl_injective,
      (B.body_simple (facePair i)).map Sum.inr_injective, ?_⟩
    simp
  · rw [joinWord, lmap]
    exact (trim_simple _ _ (A.book.simple (.inr f))).map Sum.inl_injective
  · rw [joinWord, rmap]
    exact (trim_simple _ _ (B.book.simple (.inr f))).map Sum.inr_injective

private def leftIndex : Fin 3 ⊕ F ↪ Joined (F := F) (H := H) :=
  ⟨Sum.map id Sum.inl, Sum.map_injective.mpr ⟨fun _ _ h => h, Sum.inl_injective⟩⟩

private def rightIndex : Fin 3 ⊕ H ↪ Joined (F := F) (H := H) :=
  ⟨Sum.map facePair.symm Sum.inr, Sum.map_injective.mpr ⟨facePair.symm.injective, Sum.inr_injective⟩⟩

private theorem join_mem_left (d : s.LiveDart) (g : Joined (F := F) (H := H)) :
    Sum.inl d ∈ A.joinWord B g ↔
      ∃ f, leftIndex f = g ∧ d.val ∈ A.book.word f := by
  rcases g with i | (f | f)
  · simp [joinWord, A.mem_body, leftIndex, Sum.exists]
  · simp [joinWord, A.mem_other, leftIndex, Sum.exists]
  · simp [joinWord, leftIndex, Sum.exists]

private theorem join_mem_right (d : t.LiveDart) (g : Joined (F := F) (H := H)) :
    Sum.inr d ∈ A.joinWord B g ↔
      ∃ f, rightIndex f = g ∧ d.val ∈ B.book.word f := by
  rcases g with i | (f | f)
  · simp [joinWord, B.mem_body, rightIndex, Sum.exists, Equiv.symm_apply_eq]
  · simp [joinWord, rightIndex, Sum.exists]
  · simp [joinWord, B.mem_other, rightIndex, Sum.exists]

/-- The three pairs of socket faces merge, and the ordinary faces survive. -/
def joinFaces : Faces (s.sew t portPair) (Joined (F := F) (H := H)) where
  word := A.joinWord B
  follows := A.join_follows B
  simple := A.join_simple B
  cover := by
    rintro (d | d)
    · obtain ⟨f, hf, hu⟩ := A.book.cover d.val
      refine ⟨leftIndex f, (A.join_mem_left B d _).mpr ⟨f, rfl, hf⟩, ?_⟩
      intro g hg
      obtain ⟨f', rfl, hm⟩ := (A.join_mem_left B d _).mp hg
      rw [hu _ hm]
    · obtain ⟨f, hf, hu⟩ := B.book.cover d.val
      refine ⟨rightIndex f, (A.join_mem_right B d _).mpr ⟨f, rfl, hf⟩, ?_⟩
      intro g hg
      obtain ⟨f', rfl, hm⟩ := (A.join_mem_right B d _).mp hg
      rw [hu _ hm]

@[simp] theorem join_length_seam (i : Fin 3) :
    ((A.joinFaces B).word (.inl i)).length =
      (A.book.word (.inl i)).length - 1 + ((B.book.word (.inl (facePair i))).length - 1) := by
  simp [joinFaces, joinWord]

@[simp] theorem join_length_left (f : F) :
    ((A.joinFaces B).word (.inr (.inl f))).length = (A.book.word (.inr f)).length := by
  simp [joinFaces, joinWord]

@[simp] theorem join_length_right (f : H) :
    ((A.joinFaces B).word (.inr (.inr f))).length = (B.book.word (.inr f)).length := by
  simp [joinFaces, joinWord]

theorem join_keeps_right_face (d : t.LiveDart) (f : H)
    (h : d.val ∈ B.book.word (.inr f)) :
    Sum.inr d ∈ (A.joinFaces B).word (.inr (.inr f)) := by
  exact (A.join_mem_right B d _).mpr ⟨.inr f, rfl, h⟩

theorem join_keeps_right_boundary (d : t.LiveDart) (h : d.val ∈ B.book.word (.inl 0)) :
    Sum.inr d ∈ (A.joinFaces B).word (.inl 0) := by
  exact (A.join_mem_right B d (.inl 0)).mpr ⟨.inl 0, rfl, h⟩

@[simp] theorem facePair_zero : facePair 0 = 0 := by decide +kernel
@[simp] theorem facePair_one : facePair 1 = 2 := by decide +kernel
@[simp] theorem facePair_two : facePair 2 = 1 := by decide +kernel

end SocketFaces

end Pentagulation.Strip
