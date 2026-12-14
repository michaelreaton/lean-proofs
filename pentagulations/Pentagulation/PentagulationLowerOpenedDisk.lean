import Pentagulation.PentagulationLowerOpenedDiskRim
import Pentagulation.PentagulationLowerCutRegion

/-!
# Opening the marked dual vertex

The oriented rim is the cut fence. The selected side has the unmarked
pentagons as vertices and the interior primal vertices as bounded faces.
-/

namespace Pentagulation.SphereMap

open LowerBridge
open scoped Classical

variable {n p v : ℕ} (M : SphereMap n p v)
variable (hc : ThreeConnected M.graph) (hn : 3 ≤ n)

noncomputable abbrev rimSize := Fintype.card ↥M.rimPentagons

include hc hn in
theorem three_le_rimSize : 3 ≤ M.rimSize := by
  unfold rimSize
  rw [Fintype.card_coe, M.card_rimPentagons hc hn]
  omega

private noncomputable def rimStart : ↥M.rimPentagons := by
  have h := M.three_le_rimSize hc hn
  rw [rimSize, Fintype.card_coe] at h
  let p := Finset.card_pos.mp (by omega : 0 < M.rimPentagons.card)
  exact ⟨p.choose, p.choose_spec⟩

noncomputable def rimIndex : Fin M.rimSize ≃ ↥M.rimPentagons := by
  let r := M.rimRotation hc hn
  let a := M.rimStart hc hn
  have h : r.IsCycleOn ((Finset.univ : Finset ↥M.rimPentagons) : Set ↥M.rimPentagons) := by
    simpa only [Finset.coe_univ] using M.rimRotation_cycle hc hn
  have ha : a ∈ (Finset.univ : Finset ↥M.rimPentagons) := Finset.mem_univ _
  let e (i : Fin M.rimSize) := (r ^ i.val) a
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro i j he
    exact Fin.ext (h.injOn_pow_apply ha (by simpa only [Finset.card_univ, Set.mem_Iio] using i.isLt)
      (by simpa only [Finset.card_univ, Set.mem_Iio] using j.isLt) he)
  · intro x
    obtain ⟨i, hi, he⟩ := h.exists_pow_eq ha (Finset.mem_univ x)
    exact ⟨⟨i, by simpa only [Finset.card_univ] using hi⟩, he⟩

theorem rimIndex_rotate (i : Fin M.rimSize) :
    M.rimIndex hc hn (finRotate M.rimSize i) = M.rimRotation hc hn (M.rimIndex hc hn i) := by
  let r := M.rimRotation hc hn
  let a := M.rimStart hc hn
  change (r ^ (finRotate M.rimSize i).val) a = r ((r ^ i.val) a)
  have h : r.IsCycleOn ((Finset.univ : Finset ↥M.rimPentagons) : Set ↥M.rimPentagons) := by
    simpa only [Finset.coe_univ] using M.rimRotation_cycle hc hn
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  apply (h.pow_apply_eq_pow_apply (Finset.mem_univ a)).mpr
  rw [Finset.card_univ]
  let : NeZero M.rimSize := ⟨i.pos.ne'⟩
  have hg := M.three_le_rimSize hc hn
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M.rimSize)]
  exact Nat.mod_modEq _ _

def openedOuter : Fin v := M.tail (Sum.inl ⟨0, by omega⟩)

noncomputable def openedFence : (M.dualDisk hc hn (M.openedOuter hn)).Fence M.rimSize where
  dart i := M.rimOut hc hn (M.rimIndex hc hn i)
  tail_inj := by
    intro i j h
    apply (M.rimIndex hc hn).injective
    apply Subtype.ext
    exact Option.some.inj h
  joins i := by
    change dartFace (M.reverse (M.rimOut hc hn (M.rimIndex hc hn i))) =
      some (M.rimIndex hc hn (finRotate M.rimSize i)).val
    rw [M.rimStep_face, M.rimIndex_rotate]
    rfl

theorem range_openedFence (d : Dart n p) :
    d ∈ Set.range (M.openedFence hc hn).dart ↔ M.LeavesMarked d := by
  constructor
  · rintro ⟨i, rfl⟩
    exact M.rimOut_leaves hc hn _
  · intro h
    obtain ⟨f, hf⟩ := M.rim_dart_face d (Or.inl h)
    obtain ⟨i, hi⟩ := (M.rimIndex hc hn).surjective f
    exact ⟨i, by
      change M.rimOut hc hn (M.rimIndex hc hn i) = d
      rw [hi]
      exact (M.eq_rimOut hc hn hf h).symm⟩

def openedFaceVertex (f : Option {u : Fin v // u ≠ M.openedOuter hn}) : Fin v :=
  f.elim (M.openedOuter hn) Subtype.val

theorem openedFaceVertex_face (d : Dart n p) :
    M.openedFaceVertex hn ((M.dualDisk hc hn (M.openedOuter hn)).face d) = M.tail d := by
  cases hf : (M.dualDisk hc hn (M.openedOuter hn)).face d with
  | none => exact ((M.dualDisk_face_none_iff hc hn _ _).mp hf).symm
  | some f => exact ((M.dualDisk_face_some_iff hc hn _ _ _).mp hf).symm

theorem openedFaceVertex_injective : Function.Injective (M.openedFaceVertex hn) := by
  rintro (_ | f) (_ | g) h
  · rfl
  · exact (g.property h.symm).elim
  · exact (f.property h).elim
  · exact congrArg some (Subtype.ext h)

noncomputable def openedSide : (M.openedFence hc hn).Side where
  value f := if M.OnMarked (M.openedFaceVertex hn f) then 0 else 1
  crosses d := by
    rw [M.openedFaceVertex_face, M.openedFaceVertex_face]
    change (if (M.openedFence hc hn).OnSeam d then (1 : ZMod 2) else 0) =
      (if M.OnMarked (M.tail d) then 0 else 1) +
        (if M.OnMarked (M.tail (M.reverse d)) then 0 else 1)
    have hseam : (M.openedFence hc hn).OnSeam d ↔
        M.LeavesMarked d ∨ M.LeavesMarked (M.reverse d) := by
      unfold Disk.Fence.OnSeam
      change (d ∈ Set.range (M.openedFence hc hn).dart ∨ M.reverse d ∈
        Set.range (M.openedFence hc hn).dart) ↔ _
      rw [M.range_openedFence, M.range_openedFence]
    rw [if_congr hseam rfl rfl]
    simp only [LeavesMarked, M.reverse_reverse]
    by_cases ha : M.OnMarked (M.tail d) <;> by_cases hb : M.OnMarked (M.tail (M.reverse d)) <;>
      simp [ha, hb, two_eq_zero]
  forward i := by
    rw [M.openedFaceVertex_face]
    exact ite_eq_left (M.rimOut_leaves hc hn (M.rimIndex hc hn i)).1

/-- The opened dual disk, obtained by taking the other side of the fan rim. -/
noncomputable def openedDisk :=
  (M.openedSide hc hn).disk (M.three_le_rimSize hc hn)

@[simp] theorem openedSide_takes (f : Option {u : Fin v // u ≠ M.openedOuter hn}) :
    (M.openedSide hc hn).takes f ↔ ¬ M.OnMarked (M.openedFaceVertex hn f) := by
  change (if M.OnMarked (M.openedFaceVertex hn f) then (0 : ZMod 2) else 1) = 1 ↔ _
  split_ifs <;> simp_all

theorem openedSide_keeps_iff (d : Dart n p) :
    (M.openedSide hc hn).keeps d ↔ dartFace d ≠ none ∧ dartFace (M.reverse d) ≠ none := by
  change ((M.openedSide hc hn).takes ((M.dualDisk hc hn (M.openedOuter hn)).face d) ∨
    d ∈ Set.range (M.openedFence hc hn).dart) ↔ _
  rw [M.openedSide_takes, M.openedFaceVertex_face, M.range_openedFence]
  constructor
  · rintro (h | h)
    · refine ⟨fun hd => h (M.face_eq_none_not_rim d hd).1, fun hd => h ?_⟩
      have he := (M.face_eq_none_not_rim (M.reverse d) hd).2
      rwa [M.reverse_reverse] at he
    · refine ⟨fun hd => h.2 (M.face_eq_none_not_rim d hd).2, fun hd => h.2 ?_⟩
      exact (M.face_eq_none_not_rim _ hd).1
  · rintro ⟨hd, hr⟩
    by_cases h : M.OnMarked (M.tail d)
    · exact Or.inr ⟨h, fun h' =>
        (M.dartFace_eq_none_of_marked_endpoints hc (by omega) h h').elim hd hr⟩
    · exact Or.inl h

theorem openedSide_face_isInterior (f : (M.openedSide hc hn).Faces) :
    ¬ M.OnMarked (M.openedFaceVertex hn f.val) :=
  (M.openedSide_takes hc hn f.val).mp f.property

theorem openedSide_vert_some (x : (M.openedSide hc hn).Verts) : ∃ f : Fin p, x.val = some f := by
  obtain ⟨d, hd, hx⟩ := x.property
  exact Option.ne_none_iff_exists'.mp (hx ▸ ((M.openedSide_keeps_iff hc hn d).mp hd).1)

theorem openedDisk_onBoundary_iff (x : (M.openedSide hc hn).Verts) :
    (M.openedDisk hc hn).OnBoundary x ↔ ∃ f : ↥M.rimPentagons, x.val = some f.val := by
  constructor
  · rintro ⟨d, ht, hf⟩
    have hf' := ((M.openedSide hc hn).face_none_iff d).mp hf
    obtain ⟨i, hi⟩ := hf'
    exact ⟨M.rimIndex hc hn i, (congrArg Subtype.val ht).symm.trans
      ((congrArg dartFace hi.symm).trans (M.rimOut_face hc hn _))⟩
  · rintro ⟨f, hf⟩
    obtain ⟨i, hi⟩ := (M.rimIndex hc hn).surjective f
    let d := (M.openedSide hc hn).fenceDart i
    refine ⟨d, Subtype.ext ?_, ((M.openedSide hc hn).face_none_iff d).mpr ⟨i, rfl⟩⟩
    change some (M.rimIndex hc hn i).val = x.val
    rw [hi, hf]

theorem openedDisk_degree (x : (M.openedSide hc hn).Verts) (f : Fin p) (hx : x.val = some f) :
    (M.openedDisk hc hn).degree x = if (M.rimCorners f).card = 2 then 4 else 5 := by
  classical
  let S := M.openedSide hc hn
  let A := (M.deletedPositions f)ᶜ
  let B := (Finset.univ : Finset S.Darts).filter fun d => (M.openedDisk hc hn).tail d = x
  have hm (j : Fin 5) : j ∈ A ↔ dartFace (M.reverse (Sum.inr (f, j))) ≠ none := by
    simp [A, deletedPositions]
  have ht (j : Fin 5) (hj : j ∈ A) : S.keeps (Sum.inr (f, j)) :=
    (M.openedSide_keeps_iff hc hn _).mpr ⟨by simp [dartFace], (hm j).mp hj⟩
  have hcB : A.card = B.card := by
    refine Finset.card_bij (fun j hj => ⟨Sum.inr (f, j), ht j hj⟩) ?_ ?_ ?_
    · intro j hj
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, Subtype.ext hx.symm⟩
    · intro i _ j _ he
      exact congrArg Prod.snd (Sum.inr.inj (congrArg Subtype.val he))
    · rintro ⟨d, hd⟩ hb
      have ht' := (Finset.mem_filter.mp hb).2
      have hf : dartFace d = some f := (congrArg Subtype.val ht').trans hx
      rcases d with i | ⟨f', j⟩
      · simp [dartFace] at hf
      · have he : f' = f := Option.some.inj hf
        subst f'
        exact ⟨j, (hm j).mpr ((M.openedSide_keeps_iff hc hn _).mp hd).2, rfl⟩
  change B.card = _
  rw [← hcB, show A.card = 5 - (M.deletedPositions f).card by simp [A, Finset.card_compl],
    M.card_deletedPositions hc hn]
  split_ifs <;> decide

theorem openedDisk_size (f : (M.openedSide hc hn).Faces) :
    (M.openedDisk hc hn).size f = M.dartDegree (M.openedFaceVertex hn f.val) := by
  classical
  let S := M.openedSide hc hn
  change (Finset.univ.filter fun d => S.face d = some f).card =
    (Finset.univ.filter fun d => M.tail d = M.openedFaceVertex hn f.val).card
  refine Finset.card_bij (fun d _ => d.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro d hd
    have he := (S.face_some_iff d f).mp (Finset.mem_filter.mp hd).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (M.openedFaceVertex_face hc hn _).symm.trans (congrArg (M.openedFaceVertex hn) he)⟩
  · intro d hd
    have ht := (Finset.mem_filter.mp hd).2
    have he : (M.dualDisk hc hn (M.openedOuter hn)).face d = f.val :=
      M.openedFaceVertex_injective hn ((M.openedFaceVertex_face hc hn d).trans ht)
    let d' : S.Darts := ⟨d, Or.inl (he.symm ▸ f.property)⟩
    exact ⟨d', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.face_some_iff d' f).mpr he⟩, rfl⟩

theorem openedDisk_regular : (M.openedDisk hc hn).Regular := by
  constructor
  · intro x hx
    obtain ⟨f, hf⟩ := M.openedSide_vert_some hc hn x
    have hc' : ¬ (M.rimCorners f).card = 2 := by
      intro h
      have hm : f ∈ M.rimPentagons := by
        simpa [rimPentagons] using Finset.card_pos.mp (by omega : 0 < (M.rimCorners f).card)
      exact hx ((M.openedDisk_onBoundary_iff hc hn x).mpr ⟨⟨f, hm⟩, hf⟩)
    rw [M.openedDisk_degree hc hn x f hf, ite_eq_right hc']
  · intro f
    rw [M.openedDisk_size hc hn]
    exact M.three_le_dartDegree hc _

theorem openedDisk_proper : (M.openedDisk hc hn).Proper := by
  apply (M.openedSide hc hn).disk_proper (M.three_le_rimSize hc hn)
    (M.dualDisk_proper hc hn _)
  intro h
  exact (M.openedSide_takes hc hn none).mp h ⟨⟨0, by omega⟩, rfl⟩

/-- The rim vertices are all eligible tags when the opened graph is chordless. -/
noncomputable def openedRimTag (x : (M.openedSide hc hn).Verts) : Bool :=
  decide ((M.openedDisk hc hn).OnBoundary x)

theorem openedDisk_tagSafe (h : M.RimChordless hn) :
    (M.openedDisk hc hn).TagSafe (M.openedRimTag hc hn) := by
  intro d ht hh
  obtain ⟨f, hf⟩ := (M.openedDisk_onBoundary_iff hc hn _).mp (of_decide_eq_true ht)
  obtain ⟨g, hg⟩ := (M.openedDisk_onBoundary_iff hc hn _).mp (of_decide_eq_true hh)
  change dartFace d.val = some f.val at hf
  change dartFace (M.reverse d.val) = some g.val at hg
  obtain ⟨e, he, he', hm⟩ := h f.property g.property ⟨d.val, hf, hg⟩
  have heq : e = d.val := M.dual_dart_injective hc hn (Prod.ext (he.trans hf.symm) (he'.trans hg.symm))
  subst e
  have hnot : ¬ (M.OnMarked (M.tail d.val) ∧ M.OnMarked (M.tail (M.reverse d.val))) := by
    rintro ⟨h₁, h₂⟩
    rcases M.dartFace_eq_none_of_marked_endpoints hc (by omega) h₁ h₂ with h | h
    · rw [hf] at h; simp at h
    · rw [hg] at h; simp at h
  rcases hm with h | h
  · exact Or.inl (((M.openedSide hc hn).face_none_iff d).mpr
      ((M.range_openedFence hc hn d.val).mpr ⟨h, fun h' => hnot ⟨h, h'⟩⟩))
  · exact Or.inr (((M.openedSide hc hn).face_none_iff ((M.openedSide hc hn).reverse d)).mpr
      ((M.range_openedFence hc hn _).mpr ⟨h, fun h' =>
        hnot ⟨by
          change M.OnMarked (M.tail (M.reverse (M.reverse d.val))) at h'
          rwa [M.reverse_reverse] at h', h⟩⟩))

theorem exists_openedVertex (f : Fin p) :
    ∃ x : (M.openedSide hc hn).Verts, x.val = some f := by
  have hc' : 0 < ((M.deletedPositions f)ᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin, M.card_deletedPositions hc hn]
    split_ifs <;> decide
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hc'
  have hrev : dartFace (M.reverse (Sum.inr (f, j))) ≠ none := by
    simpa [deletedPositions] using hj
  let d : (M.openedSide hc hn).Darts :=
    ⟨Sum.inr (f, j), (M.openedSide_keeps_iff hc hn _).mpr ⟨by simp [dartFace], hrev⟩⟩
  exact ⟨(M.openedSide hc hn).tail d, rfl⟩

/-- The vertices of the opened disk are all unmarked pentagons. -/
noncomputable def openedVertexEquiv : (M.openedSide hc hn).Verts ≃ Fin p := by
  let e (x : (M.openedSide hc hn).Verts) := (M.openedSide_vert_some hc hn x).choose
  have he (x : (M.openedSide hc hn).Verts) : x.val = some (e x) :=
    (M.openedSide_vert_some hc hn x).choose_spec
  refine Equiv.ofBijective e ⟨fun x y h => Subtype.ext ((he x).trans (h ▸ (he y).symm)), ?_⟩
  intro f
  obtain ⟨x, hx⟩ := M.exists_openedVertex hc hn f
  exact ⟨x, Option.some.inj ((he x).symm.trans hx)⟩

/-- The bounded faces of the opened disk are the primal vertices off the
marked cycle. -/
noncomputable def openedFaceEquiv : (M.openedSide hc hn).Faces ≃ {u : Fin v // ¬ M.OnMarked u} := by
  refine Equiv.ofBijective
    (fun f => ⟨M.openedFaceVertex hn f.val, M.openedSide_face_isInterior hc hn f⟩) ⟨?_, ?_⟩
  · intro f g h
    exact Subtype.ext (M.openedFaceVertex_injective hn (congrArg Subtype.val h))
  · rintro ⟨u, hu⟩
    have hne : u ≠ M.openedOuter hn := fun h => hu ⟨⟨0, by omega⟩, h⟩
    let f : Option {u : Fin v // u ≠ M.openedOuter hn} := some ⟨u, hne⟩
    exact ⟨⟨f, (M.openedSide_takes hc hn f).mpr hu⟩, rfl⟩

theorem card_openedVertices : Fintype.card (M.openedSide hc hn).Verts = p :=
  (Fintype.card_congr (M.openedVertexEquiv hc hn)).trans (Fintype.card_fin _)

theorem opened_boundaryLength : (M.openedDisk hc hn).boundaryLength = M.rimPentagons.card := by
  let H := M.openedDisk hc hn
  let e (x : ↥H.boundaryVertices) : ↥M.rimPentagons :=
    ((M.openedDisk_onBoundary_iff hc hn x.val).mp ((H.mem_boundaryVertices _).mp x.property)).choose
  have he (x : ↥H.boundaryVertices) : x.val.val = some (e x).val :=
    ((M.openedDisk_onBoundary_iff hc hn x.val).mp ((H.mem_boundaryVertices _).mp x.property)).choose_spec
  have hin : Function.Injective e := by
    intro x y h
    exact Subtype.ext (Subtype.ext ((he x).trans (h ▸ (he y).symm)))
  have hsurj : Function.Surjective e := by
    intro f
    obtain ⟨x, hx⟩ := M.exists_openedVertex hc hn f.val
    let d : ↥H.boundaryVertices := ⟨x, (H.mem_boundaryVertices x).mpr
      ((M.openedDisk_onBoundary_iff hc hn x).mpr ⟨f, hx⟩)⟩
    exact ⟨d, Subtype.ext (Option.some.inj ((he d).symm.trans hx))⟩
  have h := Fintype.card_congr (Equiv.ofBijective e ⟨hin, hsurj⟩)
  simpa only [Fintype.card_coe, H.card_boundaryVertices] using h

/-- The fan's excess and the bounded-face surplus of the opened disk account
for all primal degree excess. -/
theorem opened_surplus_add_marked :
    (M.openedDisk hc hn).surplus + (∑ i : Fin n, (M.dartDegree (M.tail (Sum.inl i)) - 3)) =
      ∑ u, (M.dartDegree u - 3) := by
  let marked (i : Fin n) := M.tail (Sum.inl i)
  let cost (u : Fin v) := M.dartDegree u - 3
  let A := (Finset.univ : Finset (Fin n)).image marked
  have ha (u : Fin v) : u ∈ A ↔ M.OnMarked u := by
    simp only [A, Finset.mem_image, Finset.mem_univ, true_and, OnMarked, eq_comm]
    rfl
  have he : (∑ f : (M.openedSide hc hn).Faces, cost (M.openedFaceVertex hn f.val)) =
      ∑ u ∈ Aᶜ, cost u := by
    let e := (M.openedFaceEquiv hc hn).trans (Equiv.subtypeEquivRight (fun u =>
      (not_congr (ha u)).symm.trans Finset.mem_compl.symm))
    conv_rhs => rw [← Finset.sum_coe_sort]
    exact Equiv.sum_comp e (fun u => cost u.val)
  have hs : (M.openedDisk hc hn).surplus = ∑ u ∈ Aᶜ, cost u := by
    unfold Disk.surplus
    simp only [M.openedDisk_size hc hn]
    exact he
  have hs' : (∑ i : Fin n, (M.dartDegree (M.tail (Sum.inl i)) - 3)) =
      ∑ u ∈ A, cost u :=
    (Finset.sum_image (s := Finset.univ) (f := cost) (g := marked)
      (fun _ _ _ _ h => M.boundary_simple h)).symm
  rw [hs, hs', add_comm, Finset.sum_add_sum_compl]

end Pentagulation.SphereMap
