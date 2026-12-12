import UnilluminableRooms.UnilluminableRoomsBridgeTiles
import UnilluminableRooms.UnilluminableRoomsCycle

/-! Geometry of open edges in the triangle tiling. -/

namespace UnilluminableRooms

open Set

private theorem no_cross_x {p q : Pt} (h : IsStep p q) (k : ℤ) :
    ¬ (p.1 < k ∧ k < q.1) ∧ ¬ (q.1 < k ∧ k < p.1) := by
  unfold IsStep at h
  omega

private theorem no_cross_y {p q : Pt} (h : IsStep p q) (k : ℤ) :
    ¬ (p.2 < k ∧ k < q.2) ∧ ¬ (q.2 < k ∧ k < p.2) := by
  unfold IsStep at h
  omega

private theorem no_cross_sum {p q : Pt} (h : IsStep p q) {k : ℤ} (hk : Even k) :
    ¬ (p.1+p.2 < k ∧ k < q.1+q.2) ∧
    ¬ (q.1+q.2 < k ∧ k < p.1+p.2) := by
  unfold IsStep at h
  rw [Int.even_iff] at hk
  omega

private theorem no_cross_diff {p q : Pt} (h : IsStep p q) {k : ℤ} (hk : Even k) :
    ¬ (p.1-p.2 < k ∧ k < q.1-q.2) ∧
    ¬ (q.1-q.2 < k ∧ k < p.1-p.2) := by
  unfold IsStep at h
  rw [Int.even_iff] at hk
  omega

private theorem mix_le {m n k : ℤ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (h : ¬ (m < k ∧ k < n) ∧ ¬ (n < k ∧ k < m)) :
    a*(m : ℝ)+b*(n : ℝ) ≤ (k : ℝ) ↔ m ≤ k ∧ n ≤ k := by
  have heq : a*(k : ℝ)+b*k=k := by linear_combination (k : ℝ) * hab
  constructor
  · intro hm
    constructor
    · by_contra! hmk
      have hnk : k ≤ n := by omega
      have h1 : (k : ℝ) < m := by exact_mod_cast hmk
      have h2 : (k : ℝ) ≤ n := by exact_mod_cast hnk
      linarith [mul_lt_mul_of_pos_left h1 ha, mul_le_mul_of_nonneg_left h2 hb.le]
    · by_contra! hnk
      have hmk : k ≤ m := by omega
      have h1 : (k : ℝ) ≤ m := by exact_mod_cast hmk
      have h2 : (k : ℝ) < n := by exact_mod_cast hnk
      linarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_lt_mul_of_pos_left h2 hb]
  · rintro ⟨hm,hn⟩
    have h1 : (m : ℝ) ≤ k := by exact_mod_cast hm
    have h2 : (n : ℝ) ≤ k := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 hb.le]

private theorem mix_ge {m n k : ℤ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (h : ¬ (m < k ∧ k < n) ∧ ¬ (n < k ∧ k < m)) :
    (k : ℝ) ≤ a*(m : ℝ)+b*(n : ℝ) ↔ k ≤ m ∧ k ≤ n := by
  have h' : ¬ (-m < -k ∧ -k < -n) ∧ ¬ (-n < -k ∧ -k < -m) := by omega
  have H := mix_le ha hb hab h'
  push_cast at H
  constructor
  · intro hm
    have hh := H.1 (by linarith)
    omega
  · intro hm
    have hh := H.2 (by omega)
    linarith

/-- The five linear inequalities with integer grid-line thresholds. -/
def Tile.GridBounds (t : Tile) (x : ℝ × ℝ) : Prop :=
  (t.i : ℝ) ≤ x.1 ∧ x.1 ≤ ((t.i+1 : ℤ) : ℝ) ∧
  (t.j : ℝ) ≤ x.2 ∧ x.2 ≤ ((t.j+1 : ℤ) : ℝ) ∧
  (if Even (t.i+t.j) then
    if t.upper then x.1-x.2 ≤ ((t.i-t.j : ℤ) : ℝ) else ((t.i-t.j : ℤ) : ℝ) ≤ x.1-x.2
   else
    if t.upper then ((t.i+t.j+1 : ℤ) : ℝ) ≤ x.1+x.2 else x.1+x.2 ≤ ((t.i+t.j+1 : ℤ) : ℝ))

theorem Tile.mem_region_iff_grid (t : Tile) (x : ℝ × ℝ) :
    x ∈ t.region ↔ t.GridBounds x := by
  rw [Tile.mem_region_iff]
  obtain ⟨i,j,u⟩ := t
  by_cases hE : Even (i+j) <;> cases u <;>
    simp only [Tile.MemReal, Tile.GridBounds, hE, ite_true, ite_false, Bool.false_eq_true,
      Int.cast_add, Int.cast_sub, Int.cast_one] <;>
    constructor <;> rintro ⟨h1,h2,h3,h4,h5⟩ <;> exact ⟨h1,h2,h3,h4,by linarith⟩

theorem Tile.open_step_mem_region_iff {p q : Pt} (hs : IsStep p q) {x : ℝ × ℝ}
    (hx : x ∈ openSegment ℝ (toR p) (toR q)) (t : Tile) :
    x ∈ t.region ↔ p ∈ t.verts ∧ q ∈ t.verts := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hx
  have hXle (k : ℤ) :
      (a • toR p + b • toR q).1 ≤ (k : ℝ) ↔ p.1 ≤ k ∧ q.1 ≤ k :=
    mix_le ha hb hab (no_cross_x hs k)
  have hXge (k : ℤ) :
      (k : ℝ) ≤ (a • toR p + b • toR q).1 ↔ k ≤ p.1 ∧ k ≤ q.1 :=
    mix_ge ha hb hab (no_cross_x hs k)
  have hYle (k : ℤ) :
      (a • toR p + b • toR q).2 ≤ (k : ℝ) ↔ p.2 ≤ k ∧ q.2 ≤ k :=
    mix_le ha hb hab (no_cross_y hs k)
  have hYge (k : ℤ) :
      (k : ℝ) ≤ (a • toR p + b • toR q).2 ↔ k ≤ p.2 ∧ k ≤ q.2 :=
    mix_ge ha hb hab (no_cross_y hs k)
  let z := a • toR p + b • toR q
  have hD : z.1-z.2 = a*((p.1-p.2 : ℤ) : ℝ)+b*((q.1-q.2 : ℤ) : ℝ) := by
    simp [z, toR]
    ring
  have hS : z.1+z.2 = a*((p.1+p.2 : ℤ) : ℝ)+b*((q.1+q.2 : ℤ) : ℝ) := by
    simp [z, toR]
    ring
  have hDle (k : ℤ) (hk : Even k) : z.1-z.2 ≤ (k : ℝ) ↔ p.1-p.2 ≤ k ∧ q.1-q.2 ≤ k := by
    rw [hD, mix_le ha hb hab (no_cross_diff hs hk)]
  have hDge (k : ℤ) (hk : Even k) : (k : ℝ) ≤ z.1-z.2 ↔ k ≤ p.1-p.2 ∧ k ≤ q.1-q.2 := by
    rw [hD, mix_ge ha hb hab (no_cross_diff hs hk)]
  have hSle (k : ℤ) (hk : Even k) : z.1+z.2 ≤ (k : ℝ) ↔ p.1+p.2 ≤ k ∧ q.1+q.2 ≤ k := by
    rw [hS, mix_le ha hb hab (no_cross_sum hs hk)]
  have hSge (k : ℤ) (hk : Even k) : (k : ℝ) ≤ z.1+z.2 ↔ k ≤ p.1+p.2 ∧ k ≤ q.1+q.2 := by
    rw [hS, mix_ge ha hb hab (no_cross_sum hs hk)]
  rw [← Tile.lattice_mem_region_iff, ← Tile.lattice_mem_region_iff,
    Tile.mem_region_iff_grid, Tile.mem_region_iff_grid, Tile.mem_region_iff_grid]
  change t.GridBounds z ↔ t.GridBounds (toR p) ∧ t.GridBounds (toR q)
  obtain ⟨i,j,u⟩ := t
  by_cases hE : Even (i+j)
  · have hK : Even (i-j) := by rw [Int.even_iff] at hE ⊢; omega
    cases u <;> simp only [Tile.GridBounds, hE, ite_true, ite_false, Bool.false_eq_true] <;>
      rw [hXge, hXle, hYge, hYle] <;>
      (first | rw [hDle _ hK] | rw [hDge _ hK]) <;>
      simp only [toR, ← Int.cast_sub, Int.cast_le] <;> tauto
  · have hK : Even (i+j+1) := by rw [Int.even_iff] at hE ⊢; omega
    cases u <;> simp only [Tile.GridBounds, hE, ite_true, ite_false, Bool.false_eq_true] <;>
      rw [hXge, hXle, hYge, hYle] <;>
      (first | rw [hSle _ hK] | rw [hSge _ hK]) <;>
      simp only [toR, ← Int.cast_add, Int.cast_le] <;> tauto

theorem Tile.segment_subset_region {t : Tile} {p q : Pt}
    (hp : p ∈ t.verts) (hq : q ∈ t.verts) :
    segment ℝ (toR p) (toR q) ⊆ t.region :=
  t.convex_region.segment_subset (Tile.vertex_mem_region hp) (Tile.vertex_mem_region hq)

theorem mem_both_iff_vertical {p q : Pt} (hs : IsStep p q) (hx : p.1 = q.1) (t : Tile) :
    (p ∈ t.verts ∧ q ∈ t.verts) ↔
    (t = ⟨p.1-1, min p.2 q.2, decide (Even (p.1+min p.2 q.2))⟩ ∨
     t = ⟨p.1, min p.2 q.2, decide (Even (p.1+min p.2 q.2))⟩) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨x',y'⟩ := q
  obtain ⟨i,j,u⟩ := t
  change x = x' at hx
  subst x'
  rw [mem_verts_iff, mem_verts_iff]
  simp only [IsStep] at hs
  simp only [Tile.mk.injEq]
  cases u <;>
    simp only [MemLin, false_eq_decide_iff, true_eq_decide_iff, Int.even_iff, ite_true, ite_false, Bool.false_eq_true] <;>
    omega

theorem step_exact_two {p q : Pt} (hs : IsStep p q) :
    ∃ t u : Tile, t ≠ u ∧ ∀ v : Tile, (p ∈ v.verts ∧ q ∈ v.verts) ↔ v = t ∨ v = u := by
  by_cases h : p.1 = q.1
  · exact ⟨_, _, by simp, mem_both_iff_vertical hs h⟩
  · have hk : ∃ i h, stepKey p q = some (i,h) := by
      unfold stepKey
      simp only [h, ite_false]
      split <;> exact ⟨_,_,rfl⟩
    obtain ⟨i,h,hk⟩ := hk
    exact ⟨tileAt i h, tileAt i (h+1), tileAt_ne_succ i h, mem_both_iff_of_key hs hk⟩

theorem Tile.verts_card (t : Tile) : t.verts.card = 3 := by
  obtain ⟨i,j,u⟩ := t
  by_cases h : Even (i+j) <;> cases u <;>
    simp [Tile.verts, h, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton]


theorem Tile.eq_of_verts_subset {t u : Tile} (h : t.verts ⊆ u.verts) : t = u := by
  have hsub : t.region ⊆ u.region := convexHull_mono (image_mono (by exact h))
  exact (Tile.strict_unique t.center_strict (hsub (Tile.strict_region t.center_strict))).symm


theorem toR_inj' : Function.Injective toR := by
  intro p q h
  simpa [toR, Prod.ext_iff] using h

/-- Distinct triangles sharing an edge have no third common vertex. -/
theorem common_vertex_of_shared_edge {t u : Tile} (htu : t ≠ u)
    {p q r : Pt} (hp : p ∈ t.verts) (hq : q ∈ t.verts)
    (hp' : p ∈ u.verts) (hq' : q ∈ u.verts) (hne : p ≠ q)
    (hr : r ∈ t.verts) (hr' : r ∈ u.verts) : r = p ∨ r = q := by
  classical
  by_contra! h
  have hsub : ({r,p,q} : Finset Pt) ⊆ t.verts := by simp [Finset.insert_subset_iff,hr,hp,hq]
  have hcard : ({r,p,q} : Finset Pt).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
    simp [h.1, h.2]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [t.verts_card,hcard])
  apply htu
  apply Tile.eq_of_verts_subset
  rw [← heq]
  simp [Finset.insert_subset_iff,hr',hp',hq']

theorem open_step_not_lattice {p q : Pt} (hs : IsStep p q) {x : ℝ × ℝ}
    (hx : x ∈ openSegment ℝ (toR p) (toR q)) : x ∉ range toR := by
  rintro ⟨r,rfl⟩
  obtain ⟨t,u,htu,hu⟩ := step_exact_two hs
  have ht := (hu t).2 (Or.inl rfl)
  have hu' := (hu u).2 (Or.inr rfl)
  have hr : r ∈ t.verts := (Tile.lattice_mem_region_iff _ _).1
    ((Tile.open_step_mem_region_iff hs hx t).2 ht)
  have hr' : r ∈ u.verts := (Tile.lattice_mem_region_iff _ _).1
    ((Tile.open_step_mem_region_iff hs hx u).2 hu')
  have hne : toR p ≠ toR q := fun h => isStep_ne hs (toR_inj' h)
  rcases common_vertex_of_shared_edge htu ht.1 ht.2 hu'.1 hu'.2 (isStep_ne hs) hr hr' with rfl | rfl
  · exact hne ((left_mem_openSegment_iff (𝕜 := ℝ)).1 hx)
  · exact hne ((right_mem_openSegment_iff (𝕜 := ℝ)).1 hx)

private theorem open_segment_of_coordinates {p q : Pt} {x : ℝ × ℝ} {a : ℝ}
    (ha : 0 < a) (hb : a < 1)
    (hx : x.1 = (p.1 : ℝ) + a * ((q.1 : ℝ) - p.1))
    (hy : x.2 = (p.2 : ℝ) + a * ((q.2 : ℝ) - p.2)) :
    x ∈ openSegment ℝ (toR p) (toR q) := by
  refine ⟨1-a,a,by linarith,ha,by ring,?_⟩
  apply Prod.ext
  · simp only [Prod.fst_add, real_smul_fst, toR]
    rw [hx]
    ring
  · simp only [Prod.snd_add, real_smul_snd, toR]
    rw [hy]
    ring

private theorem vertical_open_step (i j : ℤ) (x : ℝ × ℝ)
    (hx : x.1 = i) (hy : (j : ℝ) < x.2) (hy' : x.2 < (j : ℝ)+1) :
    IsStep (i,j) (i,j+1) ∧ x ∈ openSegment ℝ (toR (i,j)) (toR (i,j+1)) := by
  refine ⟨by simp [IsStep], open_segment_of_coordinates (a := x.2-j) (by linarith) (by linarith) ?_ ?_⟩
  · simp [hx]
  · push_cast
    simp <;> ring

private theorem horizontal_open_step (i j : ℤ) (x : ℝ × ℝ)
    (hx : (i : ℝ) < x.1) (hx' : x.1 < (i : ℝ)+1) (hy : x.2 = j) :
    IsStep (i,j) (i+1,j) ∧ x ∈ openSegment ℝ (toR (i,j)) (toR (i+1,j)) := by
  refine ⟨by simp [IsStep], open_segment_of_coordinates (a := x.1-i) (by linarith) (by linarith) ?_ ?_⟩
  · push_cast
    simp <;> ring
  · simp [hy]

/-- A point of a closed tile that satisfies a boundary equality and is not a lattice
point lies in the relative interior of a tiling edge. -/
theorem exists_open_step_of_non_strict {t : Tile} {x : ℝ × ℝ}
    (hx : x ∈ t.region) (hn : ¬ t.Strict x) (hl : x ∉ range toR) :
    ∃ p q : Pt, IsStep p q ∧ x ∈ openSegment ℝ (toR p) (toR q) := by
  rw [Tile.mem_region_iff] at hx
  obtain ⟨i,j,u⟩ := t
  have h1 : (i : ℝ) ≤ x.1 := hx.1
  have h2 : x.1 ≤ (i : ℝ)+1 := hx.2.1
  have h3 : (j : ℝ) ≤ x.2 := hx.2.2.1
  have h4 : x.2 ≤ (j : ℝ)+1 := hx.2.2.2.1
  have hlat (k l : ℤ) (hX : x.1 = k) (hY : x.2 = l) : False :=
    hl ⟨(k,l), Prod.ext hX.symm hY.symm⟩
  by_cases hX : x.1 = i
  · have hY : (j : ℝ) < x.2 := lt_of_le_of_ne h3 (fun e => hlat i j hX e.symm)
    have hY' : x.2 < (j : ℝ)+1 := lt_of_le_of_ne h4
      (fun e => hlat i (j+1) hX (by push_cast; exact e))
    exact ⟨(i,j),(i,j+1),vertical_open_step i j x hX hY hY'⟩
  by_cases hX' : x.1 = (i : ℝ)+1
  · have hXi : x.1 = ((i+1 : ℤ) : ℝ) := by push_cast; exact hX'
    have hY : (j : ℝ) < x.2 := lt_of_le_of_ne h3 (fun e => hlat (i+1) j hXi e.symm)
    have hY' : x.2 < (j : ℝ)+1 := lt_of_le_of_ne h4
      (fun e => hlat (i+1) (j+1) hXi (by push_cast; exact e))
    exact ⟨(i+1,j),(i+1,j+1),vertical_open_step (i+1) j x hXi hY hY'⟩
  have hX0 := lt_of_le_of_ne h1 (Ne.symm hX)
  have hX1 := lt_of_le_of_ne h2 hX'
  by_cases hY : x.2 = j
  · exact ⟨(i,j),(i+1,j),horizontal_open_step i j x hX0 hX1 hY⟩
  by_cases hY' : x.2 = (j : ℝ)+1
  · have hYj : x.2 = ((j+1 : ℤ) : ℝ) := by push_cast; exact hY'
    exact ⟨(i,j+1),(i+1,j+1),horizontal_open_step i (j+1) x hX0 hX1 hYj⟩
  have hY0 := lt_of_le_of_ne h3 (Ne.symm hY)
  have hY1 := lt_of_le_of_ne h4 hY'
  by_cases hE : Even (i+j)
  · have hd : x.1-i = x.2-j := by
      cases u <;>
        simp only [Tile.Strict, Tile.MemReal, hE, ite_true, ite_false, Bool.false_eq_true] at hn hx <;>
        have hd := fun h => hn ⟨hX0,hX1,hY0,hY1,h⟩
      all_goals linarith [hx.2.2.2.2, le_of_not_gt hd]
    refine ⟨(i,j),(i+1,j+1), ?_, open_segment_of_coordinates (a := x.1-i)
      (by linarith) (by linarith) ?_ ?_⟩
    · simp [IsStep, Int.even_iff] at hE ⊢
      omega
    · push_cast
      simp <;> ring
    · push_cast
      simp <;> linarith
  · have hd : x.1-i+(x.2-j) = 1 := by
      cases u <;>
        simp only [Tile.Strict, Tile.MemReal, hE, ite_true, ite_false, Bool.false_eq_true] at hn hx <;>
        have hd := fun h => hn ⟨hX0,hX1,hY0,hY1,h⟩
      all_goals linarith [hx.2.2.2.2, le_of_not_gt hd]
    refine ⟨(i,j+1),(i+1,j), ?_, open_segment_of_coordinates (a := x.1-i)
      (by linarith) (by linarith) ?_ ?_⟩
    · simp [IsStep, Int.even_iff] at hE ⊢
      omega
    · push_cast
      simp <;> ring
    · push_cast
      simp <;> linarith

theorem tiles_meet_in_open_edge {t u : Tile} {x : ℝ × ℝ}
    (ht : x ∈ t.region) (hu : x ∈ u.region) (hne : t ≠ u) (hl : x ∉ range toR) :
    ∃ p q : Pt, IsStep p q ∧ x ∈ openSegment ℝ (toR p) (toR q) ∧
      p ∈ t.verts ∧ q ∈ t.verts ∧ p ∈ u.verts ∧ q ∈ u.verts := by
  obtain ⟨p,q,hs,hx⟩ := exists_open_step_of_non_strict ht
    (fun h => hne (Tile.strict_unique h hu).symm) hl
  exact ⟨p,q,hs,hx,(Tile.open_step_mem_region_iff hs hx t).1 ht |>.1,
    (Tile.open_step_mem_region_iff hs hx t).1 ht |>.2,
    (Tile.open_step_mem_region_iff hs hx u).1 hu |>.1,
    (Tile.open_step_mem_region_iff hs hx u).1 hu |>.2⟩

end UnilluminableRooms
