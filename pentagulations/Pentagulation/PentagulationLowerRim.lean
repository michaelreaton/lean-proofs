import Pentagulation.PentagulationBounds
import Pentagulation.PentagulationFacial

/-!
# The pentagons at the rim of the opened dual fan

In the dual, the rim vertices are the pentagons meeting the marked face in
the primal. A pentagon sharing a marked edge contributes two boundary
corners, and every other pentagon on the rim contributes one.
-/

namespace Pentagulation

namespace SphereMap

variable {n p v : ℕ} (M : SphereMap n p v)

private theorem rotate_ne_self_rotate {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    finRotate m (finRotate m i) ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  intro e
  have hv := congrArg Fin.val e
  simp only [finRotate_apply, Fin.val_add, Fin.val_one] at hv
  by_cases h : i.val + 1 < m + 3
  · rw [Nat.mod_eq_of_lt h] at hv
    by_cases h' : i.val + 2 < m + 3
    · rw [Nat.mod_eq_of_lt h'] at hv
      omega
    · have hi : i.val + 1 + 1 = m + 3 := by omega
      rw [hi, Nat.mod_self] at hv
      omega
  · have hi : i.val + 1 = m + 3 := by omega
    rw [hi, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv
    omega

private theorem faceNext_twice_ne (hn : 3 ≤ n) (d : Dart n p) :
    faceNext n p (faceNext n p d) ≠ d := by
  intro h
  rcases d with i | ⟨f, i⟩
  · exact rotate_ne_self_rotate hn i (Sum.inl.inj h)
  · exact rotate_ne_self_rotate (by decide) i (congrArg Prod.snd (Sum.inr.inj h))

/-- On a face of length at least three, reversing an edge changes its face. -/
theorem dartFace_reverse_ne (hn : 3 ≤ n) (d : Dart n p) :
    dartFace (M.reverse d) ≠ dartFace d := by
  intro h
  have hs : faceNext n p d = M.reverse d :=
    M.eq_of_face_tail (by simpa using h.symm) (M.tail_faceNext d)
  have ht : faceNext n p (M.reverse d) = d :=
    M.eq_of_face_tail (by simpa using h) (by rw [M.tail_faceNext, M.reverse_reverse])
  rw [← hs] at ht
  exact faceNext_twice_ne hn d ht

private theorem reverse_eq_of_opposite {a b : Dart n p}
    (ht : M.tail a = M.tail (faceNext n p b))
    (hh : M.tail (faceNext n p a) = M.tail b) :
    M.reverse a = b := by
  apply M.unique_dart
  apply Prod.ext
  · change M.tail (M.reverse a) = M.tail b
    rwa [← M.tail_faceNext]
  · change M.tail (M.reverse (M.reverse a)) = M.tail (M.reverse b)
    rwa [M.reverse_reverse, ← M.tail_faceNext]

/-- The unmarked pentagon across a marked edge. -/
noncomputable def acrossMarked (hn : 3 ≤ n) (i : Fin n) : Fin p :=
  (dartFace (M.reverse (Sum.inl i))).get
    (Option.isSome_iff_ne_none.mpr (M.dartFace_reverse_ne hn (Sum.inl i)))

theorem dartFace_acrossMarked (hn : 3 ≤ n) (i : Fin n) :
    dartFace (M.reverse (Sum.inl i)) = some (M.acrossMarked hn i) := by
  exact (Option.some_get _).symm

private theorem boundary_triangle_impossible :
    ∀ (i j k : Fin 5), i ≠ j → j ≠ k → i ≠ k →
      (finRotate 5 i = j ∨ finRotate 5 j = i) →
      (finRotate 5 j = k ∨ finRotate 5 k = j) →
      (finRotate 5 i = k ∨ finRotate 5 k = i) → False := by
  decide

private theorem ne_rotate5 : ∀ j : Fin 5, j ≠ finRotate 5 j := by decide

/-- A pentagon meets the marked face in at most two distinct vertices. -/
theorem boundary_corners_le_two (hc : ThreeConnected M.graph) (hn : 0 < n)
    {f : Fin p} {i j k : Fin 5} {a b c : Fin n}
    (ha : M.tail (Sum.inr (f, i)) = M.tail (Sum.inl a))
    (hb : M.tail (Sum.inr (f, j)) = M.tail (Sum.inl b))
    (hc' : M.tail (Sum.inr (f, k)) = M.tail (Sum.inl c)) :
    i = j ∨ j = k ∨ i = k := by
  by_contra! h
  obtain ⟨hij, hjk, hik⟩ := h
  have consecutive {i' j' : Fin 5} {a' b' : Fin n} (hne : i' ≠ j')
      (ha' : M.tail (Sum.inr (f, i')) = M.tail (Sum.inl a'))
      (hb' : M.tail (Sum.inr (f, j')) = M.tail (Sum.inl b')) :
      finRotate 5 i' = j' ∨ finRotate 5 j' = i' := by
    rcases (M.boundary_contact hc hn hne ha' hb').1 with h | h
    · exact Or.inl (congrArg Prod.snd (Sum.inr.inj h))
    · exact Or.inr (congrArg Prod.snd (Sum.inr.inj h))
  exact boundary_triangle_impossible i j k hij hjk hik
    (consecutive hij ha hb) (consecutive hjk hb hc') (consecutive hik ha hc')

/-- The corner positions of a pentagon on the marked boundary. -/
noncomputable def rimCorners (f : Fin p) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter (fun j => ∃ i : Fin n,
    M.tail (Sum.inr (f, j)) = M.tail (Sum.inl i))

@[simp] theorem mem_rimCorners {f : Fin p} {j : Fin 5} :
    j ∈ M.rimCorners f ↔ ∃ i : Fin n, M.tail (Sum.inr (f, j)) = M.tail (Sum.inl i) := by
  classical
  simp [rimCorners]

theorem card_rimCorners_le_two (hc : ThreeConnected M.graph) (hn : 0 < n) (f : Fin p) :
    (M.rimCorners f).card ≤ 2 := by
  classical
  by_contra! hncard
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (M.rimCorners f).card by omega)
  have h₁ := Finset.card_erase_of_mem hi
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < ((M.rimCorners f).erase i).card by omega)
  have h₂ := Finset.card_erase_of_mem hj
  obtain ⟨k, hk⟩ := Finset.card_pos.mp
    (show 0 < (((M.rimCorners f).erase i).erase j).card by omega)
  obtain ⟨hji, hj'⟩ := Finset.mem_erase.mp hj
  obtain ⟨hkj, hk'⟩ := Finset.mem_erase.mp hk
  obtain ⟨hki, hk''⟩ := Finset.mem_erase.mp hk'
  obtain ⟨a, ha⟩ := M.mem_rimCorners.mp hi
  obtain ⟨b, hb⟩ := M.mem_rimCorners.mp hj'
  obtain ⟨c, hc'⟩ := M.mem_rimCorners.mp hk''
  rcases M.boundary_corners_le_two hc hn ha hb hc' with h | h | h
  · exact hji h.symm
  · exact hkj h.symm
  · exact hki h.symm

/-- The reverse of a marked dart is a dart of the pentagon across it. -/
theorem acrossMarked_dart (hn : 3 ≤ n) (i : Fin n) :
    ∃ j : Fin 5, M.reverse (Sum.inl i) = Sum.inr (M.acrossMarked hn i, j) := by
  have h := M.dartFace_acrossMarked hn i
  cases hd : M.reverse (Sum.inl i) with
  | inl k => simp [hd, dartFace] at h
  | inr pair =>
    obtain ⟨f, j⟩ := pair
    exact ⟨j, by simp [hd, dartFace] at h; rw [h]⟩

private theorem acrossMarked_corners (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    {i : Fin n} {j : Fin 5} (hj : M.reverse (Sum.inl i) = Sum.inr (M.acrossMarked hn i, j)) :
    M.rimCorners (M.acrossMarked hn i) = {j, finRotate 5 j} := by
  classical
  have hsub : {j, finRotate 5 j} ⊆ M.rimCorners (M.acrossMarked hn i) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact M.mem_rimCorners.mpr ⟨finRotate n i, by
        rw [← hj]
        exact (M.tail_faceNext (Sum.inl i)).symm⟩
    · exact M.mem_rimCorners.mpr ⟨i, by
        change M.tail (faceNext n p (Sum.inr (M.acrossMarked hn i, j))) = _
        rw [← hj, M.tail_rot]⟩
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  simpa [ne_rotate5 j] using M.card_rimCorners_le_two hc (by omega) (M.acrossMarked hn i)

/-- Each rim pentagon sharing a marked edge corresponds to exactly one such edge. -/
theorem acrossMarked_injective (hc : ThreeConnected M.graph) (hn : 3 ≤ n) :
    Function.Injective (M.acrossMarked hn) := by
  intro i k he
  obtain ⟨j, hj⟩ := M.acrossMarked_dart hn i
  obtain ⟨l, hl⟩ := M.acrossMarked_dart hn k
  have hcorners := (M.acrossMarked_corners hc hn hj).symm.trans
    ((congrArg M.rimCorners he).trans (M.acrossMarked_corners hc hn hl))
  have hpositions :
      ∀ a b : Fin 5, ({a, finRotate 5 a} : Finset (Fin 5)) = {b, finRotate 5 b} → a = b := by
    decide
  have hjl : j = l := hpositions j l hcorners
  apply Sum.inl.inj (β := Fin p × Fin 5)
  apply M.reverse.injective
  rw [hj, hl, he, hjl]

theorem exists_acrossMarked_iff (hc : ThreeConnected M.graph) (hn : 3 ≤ n) (f : Fin p) :
    (∃ i, M.acrossMarked hn i = f) ↔ (M.rimCorners f).card = 2 := by
  classical
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := M.acrossMarked_dart hn i
    simp [M.acrossMarked_corners hc hn hj]
  · intro hcard
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (M.rimCorners f).card by omega)
    have he := Finset.card_erase_of_mem hj
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < ((M.rimCorners f).erase j).card by omega)
    obtain ⟨hkj, hk⟩ := Finset.mem_erase.mp hk
    obtain ⟨a, ha⟩ := M.mem_rimCorners.mp hj
    obtain ⟨b, hb⟩ := M.mem_rimCorners.mp hk
    have across {j k : Fin 5} {a b : Fin n}
        (ha : M.tail (Sum.inr (f, j)) = M.tail (Sum.inl a))
        (hb : M.tail (Sum.inr (f, k)) = M.tail (Sum.inl b))
        (hjk : faceNext n p (Sum.inr (f, j)) = Sum.inr (f, k))
        (hboundary : faceNext n p (Sum.inl a) = Sum.inl b ∨
          faceNext n p (Sum.inl b) = Sum.inl a) : ∃ i, M.acrossMarked hn i = f := by
      rcases hboundary with hab | hba
      · have hbad : (Sum.inr (f, j) : Dart n p) = Sum.inl a := by
          apply M.unique_dart
          change (M.tail (Sum.inr (f, j)), M.tail (M.reverse (Sum.inr (f, j)))) =
            (M.tail (Sum.inl a), M.tail (M.reverse (Sum.inl a)))
          rw [← M.tail_faceNext, ← M.tail_faceNext, hjk, hab, ha, hb]
        cases hbad
      · have hrev : M.reverse (Sum.inl b) = Sum.inr (f, j) :=
          M.reverse_eq_of_opposite (by rw [hjk, hb]) (by rw [hba, ha])
        refine ⟨b, Option.some.inj ?_⟩
        rw [← M.dartFace_acrossMarked hn b, hrev]
        rfl
    obtain ⟨hface, hboundary⟩ := M.boundary_contact hc (by omega) hkj.symm ha hb
    rcases hface with hjk | hkj
    · exact across ha hb hjk hboundary
    · exact across hb ha hkj hboundary.symm

/-- The degree of a primal vertex, measured by the darts leaving it. -/
noncomputable def dartDegree (u : Fin v) : ℕ := by
  classical
  exact (Finset.univ.filter (fun d : Dart n p => M.tail d = u)).card

theorem dartDegree_eq_degree [DecidableRel M.graph.Adj] (u : Fin v) :
    M.dartDegree u = M.graph.degree u := by
  classical
  let A := Finset.univ.filter (fun d : Dart n p => M.tail d = u)
  let e : {d // d ∈ A} ≃ M.graph.neighborSet u := Equiv.ofBijective
    (fun d => ⟨M.tail (M.reverse d.1), d.1, (Finset.mem_filter.mp d.2).2, rfl⟩)
    ⟨fun a b h => by
      apply Subtype.ext
      apply M.unique_dart
      exact Prod.ext ((Finset.mem_filter.mp a.2).2.trans (Finset.mem_filter.mp b.2).2.symm)
        (congrArg Subtype.val h), by
      rintro ⟨w, d, hd, hw⟩
      exact ⟨⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩, Subtype.ext hw⟩⟩
  have h := Fintype.card_congr e
  rw [Fintype.card_coe, SimpleGraph.card_neighborSet_eq_degree] at h
  exact h

theorem three_le_dartDegree (hc : ThreeConnected M.graph) (u : Fin v) :
    3 ≤ M.dartDegree u := by
  classical
  rw [M.dartDegree_eq_degree]
  exact hc.degree_ge_three u

/-- In the primal, the total degree excess is twice the dual face surplus. -/
theorem sum_dartDegree_sub_three (hc : ThreeConnected M.graph) :
    2 * (∑ u, (M.dartDegree u - 3)) + n + 6 = p := by
  classical
  have hsum : ∑ u, M.dartDegree u = n + 5 * p := by
    unfold dartDegree
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simpa using (card_dart (n := n) (p := p))
  have hd : ∀ u : Fin v, M.dartDegree u - 3 + 3 = M.dartDegree u :=
    fun u => Nat.sub_add_cancel (M.three_le_dartDegree hc u)
  have : (∑ u, (M.dartDegree u - 3)) + 3 * v = n + 5 * p := by
    rw [← hsum, ← Finset.sum_congr rfl (fun u _ => hd u), Finset.sum_add_distrib]
    simp [Nat.mul_comm]
  have he := M.euler
  omega

/-- The pentagons whose dual vertices lie on the rim of the opened fan. -/
noncomputable def rimPentagons : Finset (Fin p) := by
  classical
  exact Finset.univ.filter (fun f => 0 < (M.rimCorners f).card)

/-- The excess degrees at marked vertices count the detours along the dual rim. -/
theorem card_rimPentagons (hc : ThreeConnected M.graph) (hn : 3 ≤ n) :
    M.rimPentagons.card = n + ∑ i : Fin n, (M.dartDegree (M.tail (Sum.inl i)) - 3) := by
  classical
  let A (i : Fin n) := Finset.univ.filter (fun d : Dart n p => M.tail d = M.tail (Sum.inl i))
  let R := (Finset.univ : Finset (Fin n)).biUnion A
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint A := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro d hdi hdj
    exact hij (M.boundary_simple
      ((Finset.mem_filter.mp hdi).2.symm.trans (Finset.mem_filter.mp hdj).2))
  have hcard : R.card = ∑ i : Fin n, M.dartDegree (M.tail (Sum.inl i)) :=
    Finset.card_biUnion hdisj
  have hR (d : Dart n p) : d ∈ R ↔ ∃ i : Fin n, M.tail d = M.tail (Sum.inl i) := by
    simp [R, A]
  let e : {d // d ∈ R} ≃ Fin n ⊕ (Σ f : Fin p, {j // j ∈ M.rimCorners f}) :=
    { toFun := by
        rintro ⟨i | ⟨f, j⟩, hd⟩
        · exact Sum.inl i
        · exact Sum.inr ⟨f, j, M.mem_rimCorners.mpr ((hR _).mp hd)⟩
      invFun := by
        rintro (i | ⟨f, j, hj⟩)
        · exact ⟨Sum.inl i, (hR _).mpr ⟨i, rfl⟩⟩
        · exact ⟨Sum.inr (f, j), (hR _).mpr (M.mem_rimCorners.mp hj)⟩
      left_inv := by rintro ⟨i | ⟨f, j⟩, hd⟩ <;> rfl
      right_inv := by rintro (i | ⟨f, j, hj⟩) <;> rfl }
  have hsum := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma] at hsum
  simp only [Fintype.card_coe] at hsum
  have himage : (Finset.univ.image (M.acrossMarked hn)) =
      Finset.univ.filter (fun f => (M.rimCorners f).card = 2) := by
    ext f
    simpa using M.exists_acrossMarked_iff hc hn f
  have htwo : (Finset.univ.filter (fun f => (M.rimCorners f).card = 2)).card = n := by
    rw [← himage, Finset.card_image_of_injective _ (M.acrossMarked_injective hc hn)]
    simp
  have hsum' : ∑ f, (M.rimCorners f).card = M.rimPentagons.card + n := by
    calc
      _ = ∑ f : Fin p, ((if 0 < (M.rimCorners f).card then (1 : ℕ) else 0) +
          (if (M.rimCorners f).card = 2 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro f _
        have := M.card_rimCorners_le_two hc (by omega) f
        split_ifs <;> omega
      _ = _ := by simp [Finset.sum_add_distrib, htwo, rimPentagons]
  have hdegree : ∑ i : Fin n, M.dartDegree (M.tail (Sum.inl i)) =
      (∑ i : Fin n, (M.dartDegree (M.tail (Sum.inl i)) - 3)) + 3 * n := by
    conv_lhs =>
      arg 2
      intro i
      rw [← Nat.sub_add_cancel (M.three_le_dartDegree hc (M.tail (Sum.inl i)))]
    simp [Finset.sum_add_distrib, Nat.mul_comm]
  omega

/-- The number of pentagons strictly off the marked face, plus the excess
on marked vertices, is six plus twice the total degree excess. -/
theorem card_off_rim_add_excess (hc : ThreeConnected M.graph) (hn : 3 ≤ n) :
    M.rimPentagonsᶜ.card + (∑ i : Fin n, (M.dartDegree (M.tail (Sum.inl i)) - 3)) =
      6 + 2 * (∑ u, (M.dartDegree u - 3)) := by
  classical
  have hsum := M.sum_dartDegree_sub_three hc
  have hcard := M.card_rimPentagons hc hn
  have hle : M.rimPentagons.card ≤ p := by
    simpa using (Finset.card_le_univ M.rimPentagons)
  rw [Finset.card_compl, Fintype.card_fin]
  omega

/-- Every potential counterexample to the target bound has at most twelve
pentagons strictly off the marked face. -/
theorem card_off_rim_le_twelve (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    (hp : p < n + 14) : M.rimPentagonsᶜ.card ≤ 12 := by
  have hsum := M.sum_dartDegree_sub_three hc
  have hcard := M.card_off_rim_add_excess hc hn
  omega

/-- The marked fan spends at most the total surplus. -/
theorem marked_excess_le_total :
    (∑ i : Fin n, (M.dartDegree (M.tail (Sum.inl i)) - 3)) ≤
      ∑ u, (M.dartDegree u - 3) := by
  classical
  let marked (i : Fin n) := M.tail (Sum.inl i)
  rw [← Finset.sum_image (f := fun u => M.dartDegree u - 3)
    (s := Finset.univ) (g := marked) (fun _ _ _ _ h => M.boundary_simple h)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The marked primal boundary is induced in the underlying primal graph. -/
theorem boundary_adj_iff (hc : ThreeConnected M.graph) (hn : 0 < n) (i j : Fin n) :
    M.graph.Adj (M.tail (Sum.inl i)) (M.tail (Sum.inl j)) ↔
      finRotate n i = j ∨ finRotate n j = i := by
  constructor
  · rintro ⟨d, hd, he⟩
    have hnext := (M.tail_faceNext d).trans he
    rcases d with k | ⟨f, k⟩
    · have hki : k = i := M.boundary_simple hd
      have hkj : finRotate n k = j := M.boundary_simple hnext
      exact Or.inl (hki ▸ hkj)
    · have hnstep : k ≠ finRotate 5 k := ne_rotate5 k
      obtain ⟨_, h⟩ := M.boundary_contact hc hn hnstep hd hnext
      exact h.imp Sum.inl.inj Sum.inl.inj
  · rintro (h | h)
    · exact ⟨Sum.inl i, rfl, (M.tail_faceNext (Sum.inl i)).symm.trans
        (congrArg (fun k => M.tail (Sum.inl k)) h)⟩
    · exact M.graph.adj_symm ⟨Sum.inl j, rfl, (M.tail_faceNext (Sum.inl j)).symm.trans
        (congrArg (fun k => M.tail (Sum.inl k)) h)⟩

private theorem common_corners_eq (hc : ThreeConnected M.graph) (hn : 0 < n)
    {a b c a' b' c' : Dart n p}
    (hab : dartFace a = dartFace b) (hac : dartFace a = dartFace c)
    (hab' : dartFace a' = dartFace b') (hac' : dartFace a' = dartFace c')
    (hff : dartFace a ≠ dartFace a')
    (ha : M.tail a = M.tail a') (hb : M.tail b = M.tail b') (hc' : M.tail c = M.tail c') :
    a = b ∨ b = c ∨ a = c := by
  have no_pentagon_triangle {x y z : Dart n p} (hface : (dartFace x).isSome = true)
      (hxy : dartFace x = dartFace y) (hxz : dartFace x = dartFace z)
      (hne : x ≠ y) (hne' : y ≠ z) (hne'' : x ≠ z)
      (adj : faceNext n p x = y ∨ faceNext n p y = x)
      (adj' : faceNext n p y = z ∨ faceNext n p z = y)
      (adj'' : faceNext n p x = z ∨ faceNext n p z = x) : False := by
    rcases x with i | ⟨f, i⟩
    · simp [dartFace] at hface
    rcases y with j | ⟨g, j⟩
    · simp [dartFace] at hxy
    rcases z with k | ⟨l, k⟩
    · simp [dartFace] at hxz
    have hfg : f = g := by simpa [dartFace] using hxy
    have hfl : f = l := by simpa [dartFace] using hxz
    subst g l
    exact boundary_triangle_impossible i j k
      (fun h => hne (by rw [h])) (fun h => hne' (by rw [h])) (fun h => hne'' (by rw [h]))
      (adj.imp (fun h => congrArg Prod.snd (Sum.inr.inj h)) (fun h => congrArg Prod.snd (Sum.inr.inj h)))
      (adj'.imp (fun h => congrArg Prod.snd (Sum.inr.inj h)) (fun h => congrArg Prod.snd (Sum.inr.inj h)))
      (adj''.imp (fun h => congrArg Prod.snd (Sum.inr.inj h)) (fun h => congrArg Prod.snd (Sum.inr.inj h)))
  by_contra! h
  obtain ⟨h₁, h₂, h₃⟩ := h
  by_cases hf : (dartFace a).isSome = true
  · exact no_pentagon_triangle hf hab hac h₁ h₂ h₃
      (M.consecutive_of_shared hc hn hab hab' hff h₁ ha hb)
      (M.consecutive_of_shared hc hn (hab.symm.trans hac) (hab'.symm.trans hac')
        (by rwa [← hab, ← hab']) h₂ hb hc')
      (M.consecutive_of_shared hc hn hac hac' hff h₃ ha hc')
  · have hf' : (dartFace a').isSome = true :=
      Option.isSome_iff_ne_none.mpr ((Option.not_isSome_iff_eq_none.mp hf) ▸ hff.symm)
    have h₁' : a' ≠ b' := fun h => h₁ (M.eq_of_face_tail hab (ha.trans (h ▸ hb.symm)))
    have h₂' : b' ≠ c' := fun h => h₂
      (M.eq_of_face_tail (hab.symm.trans hac) (hb.trans (h ▸ hc'.symm)))
    have h₃' : a' ≠ c' := fun h => h₃ (M.eq_of_face_tail hac (ha.trans (h ▸ hc'.symm)))
    exact no_pentagon_triangle hf' hab' hac' h₁' h₂' h₃'
      (M.consecutive_of_shared hc hn hab' hab hff.symm h₁' ha.symm hb.symm)
      (M.consecutive_of_shared hc hn (hab'.symm.trans hac') (hab.symm.trans hac)
        (by rw [← hab, ← hab']; exact hff.symm) h₂' hb.symm hc'.symm)
      (M.consecutive_of_shared hc hn hac' hac hff.symm h₃' ha.symm hc'.symm)

/-- The ordered pair of incident faces identifies a dual dart. -/
theorem dual_dart_injective (hc : ThreeConnected M.graph) (hn : 3 ≤ n) :
    Function.Injective (fun d => (dartFace d, dartFace (M.reverse d))) := by
  intro a b h
  have hf : dartFace a = dartFace b := congrArg Prod.fst h
  have hg : dartFace (M.reverse a) = dartFace (M.reverse b) := congrArg Prod.snd h
  have hff : dartFace a ≠ dartFace (faceNext n p (M.reverse a)) := by
    simpa using (M.dartFace_reverse_ne hn a).symm
  have ha : M.tail a = M.tail (faceNext n p (M.reverse a)) := (M.tail_rot a).symm
  have hb := M.tail_faceNext a
  have common {c c' : Dart n p} (hf' : dartFace a = dartFace c)
      (hg' : dartFace (M.reverse a) = dartFace c') (ht : M.tail c = M.tail c') :
      faceNext n p a = c ∨ a = c := by
    rcases M.common_corners_eq hc (by omega) (by simp) hf' (by simp)
        (by simpa using hg') hff ha hb ht with h | h | h
    · exact (M.faceNext_ne a h.symm).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases common hf (by simpa using hg) (M.tail_rot b).symm with he | he
  · rcases common (by simpa using hf) hg (M.tail_faceNext b) with he' | he'
    · exact (M.faceNext_ne b (he'.symm.trans he)).elim
    · exact (faceNext_twice_ne hn a (by rw [he, ← he'])).elim
  · exact he

/-- If two dual faces share two vertices, the vertices are consecutive in
the first dual face. The successor in a dual face is the primal rotation. -/
theorem dual_consecutive_of_shared (hc : ThreeConnected M.graph) (hn : 0 < n)
    {a b a' b' : Dart n p}
    (hu : M.tail a = M.tail b) (hw : M.tail a' = M.tail b')
    (huw : M.tail a ≠ M.tail a')
    (ha : dartFace a = dartFace a') (hb : dartFace b = dartFace b')
    (hab : dartFace a ≠ dartFace b) :
    faceNext n p (M.reverse a) = b ∨ faceNext n p (M.reverse b) = a := by
  have oriented {x y x' y' : Dart n p}
      (hx : dartFace x = dartFace x') (hy : dartFace y = dartFace y')
      (hxy : dartFace x ≠ dartFace y)
      (hu : M.tail x = M.tail y) (hw : M.tail x' = M.tail y')
      (hne : M.tail x ≠ M.tail x') (hs : faceNext n p x = x') :
      M.reverse x = y' ∧ faceNext n p (M.reverse x) = y := by
    rcases M.consecutive_of_shared hc hn hy hx hxy.symm
      (fun e => hne (hu.trans ((congrArg M.tail e).trans hw.symm))) hu.symm hw.symm with h | h
    · have he : x = y := by
        apply M.unique_dart
        change (M.tail x, M.tail (M.reverse x)) = (M.tail y, M.tail (M.reverse y))
        rw [← M.tail_faceNext, ← M.tail_faceNext, hs, h, hu, hw]
      exact (hxy (congrArg dartFace he)).elim
    · have he : M.reverse x = y' :=
        M.reverse_eq_of_opposite (by rwa [h]) (by rwa [hs])
      refine ⟨he, ?_⟩
      apply M.eq_of_face_tail
      · simpa using (congrArg dartFace he).trans hy.symm
      · exact (M.tail_rot x).trans hu
  rcases M.consecutive_of_shared hc hn ha hb hab (fun e => huw (congrArg M.tail e)) hu hw with h | h
  · exact Or.inl (oriented ha hb hab hu hw huw h).2
  · have he := (oriented ha.symm hb.symm (by rwa [← ha, ← hb]) hw hu huw.symm h).1
    have here : M.reverse b = a' := by rw [← he, M.reverse_reverse]
    exact Or.inr (here ▸ h)

/-- A dual face boundary is induced in the dual graph. In particular a
diagonal in a dual face cannot duplicate an existing edge. -/
theorem dual_consecutive_of_edge (hc : ThreeConnected M.graph) (hn : 0 < n)
    {a b d : Dart n p} (hu : M.tail a = M.tail b)
    (ha : dartFace a = dartFace d) (hb : dartFace b = dartFace (M.reverse d))
    (hab : dartFace a ≠ dartFace b) :
    faceNext n p (M.reverse a) = b ∨ faceNext n p (M.reverse b) = a := by
  by_cases he : M.tail a = M.tail d
  · exact M.dual_consecutive_of_shared hc hn hu (M.tail_faceNext d)
      (by rw [M.tail_faceNext, he]; exact M.endpoints_ne d)
      (ha.trans (dartFace_faceNext d).symm) hb hab
  · exact M.dual_consecutive_of_shared hc hn hu (M.tail_rot d).symm he
      ha (hb.trans (dartFace_faceNext (M.reverse d)).symm) hab

end SphereMap

end Pentagulation
