import UnilluminableRooms.UnilluminableRoomsTiles

/-!
# Geometry of individual triangles and the lattice-point bridges

The closed triangular tiles of the tiling in §2.2 of de Winter and Tokarsky,
arXiv:2611.13226v1, are described by affine inequalities. All distances in
`ℝ × ℝ` below use Mathlib's product metric, which induces the plane topology.
-/

namespace UnilluminableRooms

open Set
open scoped Topology

private theorem mem_triangle {a b c x : ℝ × ℝ} :
    x ∈ convexHull ℝ {a, b, c} ↔
      ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
        u • a + v • b + w • c = x := by
  constructor
  · change x ∈ convexHull ℝ {a,b,c} → x ∈ {z | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w=1 ∧ u • a + v • b + w • c = z}
    intro hx
    exact convexHull_min (𝕜 := ℝ) (s := {a,b,c})
      (t := {z | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w=1 ∧ u • a + v • b + w • c = z}) (by
      intro z hz
      simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by
      rw [convex_iff_add_mem]
      rintro x ⟨u, v, w, hu, hv, hw, hs, rfl⟩ y ⟨u', v', w', hu', hv', hw', hs', rfl⟩
        p q hp hq hpq
      refine ⟨p*u+q*u', p*v+q*v', p*w+q*w', by positivity, by positivity,
        by positivity, ?_, ?_⟩
      · linear_combination p * hs + q * hs' + hpq
      · module) hx
  · rintro ⟨u, v, w, hu, hv, hw, hs, rfl⟩
    refine mem_convexHull_of_exists_fintype ![u,v,w] ![a,b,c] ?_ ?_ ?_ ?_
    · intro i
      fin_cases i <;> assumption
    · simpa [Fin.sum_univ_three] using hs
    · intro i
      fin_cases i <;> simp
    · simp [Fin.sum_univ_three]

/-- Closed half-plane description of a tile in real coordinates. -/
def Tile.MemReal (t : Tile) (x : ℝ × ℝ) : Prop :=
  (t.i : ℝ) ≤ x.1 ∧ x.1 ≤ (t.i : ℝ) + 1 ∧
  (t.j : ℝ) ≤ x.2 ∧ x.2 ≤ (t.j : ℝ) + 1 ∧
  (if Even (t.i + t.j) then
    if t.upper then x.1 - t.i ≤ x.2 - t.j else x.2 - t.j ≤ x.1 - t.i
   else
    if t.upper then 1 ≤ x.1 - t.i + (x.2 - t.j) else x.1 - t.i + (x.2 - t.j) ≤ 1)

private theorem lower_even_triangle (i j : ℝ) (x : ℝ × ℝ) :
    x ∈ convexHull ℝ ({(i,j), (i+1,j), (i+1,j+1)} : Set (ℝ × ℝ)) ↔
      i ≤ x.1 ∧ x.1 ≤ i+1 ∧ j ≤ x.2 ∧ x.2 ≤ j+1 ∧ x.2-j ≤ x.1-i := by
  rw [mem_triangle]
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,hs,hx⟩
    have hx1 := congrArg Prod.fst hx
    have hx2 := congrArg Prod.snd hx
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hx1 hx2
    have X : x.1 = i+(v+w) := by linear_combination -hx1 + i*hs
    have Y : x.2 = j+(w) := by linear_combination -hx2 + j*hs
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1,h2,h3,h4,h5⟩
    refine ⟨i+1-x.1, x.1-i-(x.2-j), x.2-j, by linarith, by linarith, by linarith,
      by ring, ?_⟩
    ext <;> simp <;> ring

private theorem upper_even_triangle (i j : ℝ) (x : ℝ × ℝ) :
    x ∈ convexHull ℝ ({(i,j), (i,j+1), (i+1,j+1)} : Set (ℝ × ℝ)) ↔
      i ≤ x.1 ∧ x.1 ≤ i+1 ∧ j ≤ x.2 ∧ x.2 ≤ j+1 ∧ x.1-i ≤ x.2-j := by
  rw [mem_triangle]
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,hs,hx⟩
    have hx1 := congrArg Prod.fst hx
    have hx2 := congrArg Prod.snd hx
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hx1 hx2
    have X : x.1 = i+(w) := by linear_combination -hx1 + i*hs
    have Y : x.2 = j+(v+w) := by linear_combination -hx2 + j*hs
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1,h2,h3,h4,h5⟩
    refine ⟨j+1-x.2, x.2-j-(x.1-i), x.1-i, by linarith, by linarith, by linarith,
      by ring, ?_⟩
    ext <;> simp <;> ring

private theorem lower_odd_triangle (i j : ℝ) (x : ℝ × ℝ) :
    x ∈ convexHull ℝ ({(i,j), (i+1,j), (i,j+1)} : Set (ℝ × ℝ)) ↔
      i ≤ x.1 ∧ x.1 ≤ i+1 ∧ j ≤ x.2 ∧ x.2 ≤ j+1 ∧ x.1-i+(x.2-j) ≤ 1 := by
  rw [mem_triangle]
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,hs,hx⟩
    have hx1 := congrArg Prod.fst hx
    have hx2 := congrArg Prod.snd hx
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hx1 hx2
    have X : x.1 = i+(v) := by linear_combination -hx1 + i*hs
    have Y : x.2 = j+(w) := by linear_combination -hx2 + j*hs
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1,h2,h3,h4,h5⟩
    refine ⟨1-(x.1-i)-(x.2-j), x.1-i, x.2-j, by linarith, by linarith, by linarith,
      by ring, ?_⟩
    ext <;> simp <;> ring

private theorem upper_odd_triangle (i j : ℝ) (x : ℝ × ℝ) :
    x ∈ convexHull ℝ ({(i+1,j), (i+1,j+1), (i,j+1)} : Set (ℝ × ℝ)) ↔
      i ≤ x.1 ∧ x.1 ≤ i+1 ∧ j ≤ x.2 ∧ x.2 ≤ j+1 ∧ 1 ≤ x.1-i+(x.2-j) := by
  rw [mem_triangle]
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,hs,hx⟩
    have hx1 := congrArg Prod.fst hx
    have hx2 := congrArg Prod.snd hx
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hx1 hx2
    have X : x.1 = i+(u+v) := by linear_combination -hx1 + i*hs
    have Y : x.2 = j+(v+w) := by linear_combination -hx2 + j*hs
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1,h2,h3,h4,h5⟩
    refine ⟨j+1-x.2, x.1-i+(x.2-j)-1, i+1-x.1, by linarith, by linarith, by linarith,
      by ring, ?_⟩
    ext <;> simp <;> ring

theorem Tile.mem_region_iff (t : Tile) (x : ℝ × ℝ) : x ∈ t.region ↔ t.MemReal x := by
  obtain ⟨i,j,u⟩ := t
  by_cases h : Even (i+j)
  · cases u <;> simp [Tile.region, Tile.verts, Tile.MemReal, h, toR, lower_even_triangle,
      upper_even_triangle]
  · cases u <;> simp [Tile.region, Tile.verts, Tile.MemReal, h, toR, lower_odd_triangle,
      upper_odd_triangle]

theorem Tile.vertex_mem_region {t : Tile} {p : Pt} (hp : p ∈ t.verts) :
    toR p ∈ t.region :=
  subset_convexHull ℝ _ ⟨p, hp, rfl⟩

theorem Tile.lattice_mem_region_iff (t : Tile) (p : Pt) :
    toR p ∈ t.region ↔ p ∈ t.verts := by
  rw [t.mem_region_iff, mem_verts_iff']
  obtain ⟨i,j,u⟩ := t
  obtain ⟨a,b⟩ := p
  simp only [Tile.MemReal, MemLin, toR, Int.even_iff]
  cases u <;> split_ifs <;> simp <;> norm_cast <;> omega

theorem bridgeInRoom : BridgeInRoom := by
  intro R p
  simp [region, Tile.lattice_mem_region_iff, InRoom]



theorem Tile.isClosed_region (t : Tile) : IsClosed t.region :=
  (t.verts.finite_toSet.image toR).isClosed_convexHull ℝ

theorem Tile.convex_region (t : Tile) : Convex ℝ t.region :=
  convex_convexHull ℝ _

theorem mem_region_iff_exists (R : Finset Tile) (x : ℝ × ℝ) :
    x ∈ region R ↔ ∃ t ∈ R, x ∈ t.region := by
  simp [region]

theorem isClosed_region (R : Finset Tile) : IsClosed (region R) :=
  isClosed_biUnion_finset fun t _ => t.isClosed_region

/-- The five strict inequalities in the closed tile description. -/
def Tile.Strict (t : Tile) (x : ℝ × ℝ) : Prop :=
  (t.i : ℝ) < x.1 ∧ x.1 < (t.i : ℝ) + 1 ∧
  (t.j : ℝ) < x.2 ∧ x.2 < (t.j : ℝ) + 1 ∧
  (if Even (t.i + t.j) then
    if t.upper then x.1 - t.i < x.2 - t.j else x.2 - t.j < x.1 - t.i
   else
    if t.upper then 1 < x.1 - t.i + (x.2 - t.j) else x.1 - t.i + (x.2 - t.j) < 1)

theorem Tile.strict_region {t : Tile} {x : ℝ × ℝ} (h : t.Strict x) : x ∈ t.region := by
  rw [t.mem_region_iff]
  obtain ⟨i,j,u⟩ := t
  by_cases hE : Even (i+j) <;> cases u <;>
    simp only [Tile.Strict, Tile.MemReal, hE, ite_true, ite_false, Bool.false_eq_true] at h ⊢ <;>
    exact ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.le⟩

private theorem isOpen_conj {p q : (ℝ × ℝ) → Prop}
    (hp : IsOpen {x | p x}) (hq : IsOpen {x | q x}) : IsOpen {x | p x ∧ q x} :=
  hp.inter hq

theorem Tile.isOpen_strict (t : Tile) : IsOpen {x | t.Strict x} := by
  obtain ⟨i,j,u⟩ := t
  by_cases hE : Even (i+j) <;> cases u <;>
    simp only [Tile.Strict, hE, ite_true, ite_false, Bool.false_eq_true] <;>
    apply isOpen_conj (isOpen_lt continuous_const continuous_fst) <;>
    apply isOpen_conj (isOpen_lt continuous_fst continuous_const) <;>
    apply isOpen_conj (isOpen_lt continuous_const continuous_snd) <;>
    apply isOpen_conj (isOpen_lt continuous_snd continuous_const) <;>
    apply isOpen_lt <;> fun_prop

theorem Tile.strict_interior {t : Tile} {x : ℝ × ℝ} (h : t.Strict x) :
    x ∈ interior t.region :=
  interior_maximal (fun _ => Tile.strict_region) t.isOpen_strict h

noncomputable def Tile.center (t : Tile) : ℝ × ℝ :=
  ((t.i : ℝ) + 1/2, (t.j : ℝ) + if t.upper then 3/4 else 1/4)

theorem Tile.center_strict (t : Tile) : t.Strict t.center := by
  obtain ⟨i,j,u⟩ := t
  by_cases hE : Even (i+j) <;> cases u <;> norm_num [Tile.Strict, Tile.center, hE]

theorem Tile.strict_unique {t u : Tile} {x : ℝ × ℝ} (ht : t.Strict x) (hu : x ∈ u.region) :
    u = t := by
  have ht' := ht
  rw [u.mem_region_iff] at hu
  have a := ht.1
  have b := ht.2.1
  have c := ht.2.2.1
  have d := ht.2.2.2.1
  have hi : t.i = u.i := by
    have hu1 := hu.1
    have hu2 := hu.2.1
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have H : (t.i : ℝ) + 1 ≤ u.i := by exact_mod_cast (show t.i + 1 ≤ u.i by omega)
      linarith
    · have H : (u.i : ℝ) + 1 ≤ t.i := by exact_mod_cast (show u.i + 1 ≤ t.i by omega)
      linarith
  have hj : t.j = u.j := by
    have hu1 := hu.2.2.1
    have hu2 := hu.2.2.2.1
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have H : (t.j : ℝ) + 1 ≤ u.j := by exact_mod_cast (show t.j + 1 ≤ u.j by omega)
      linarith
    · have H : (u.j : ℝ) + 1 ≤ t.j := by exact_mod_cast (show u.j + 1 ≤ t.j by omega)
      linarith
  obtain ⟨i,j,v⟩ := t
  obtain ⟨i',j',w⟩ := u
  dsimp at hi hj
  subst i' j'
  by_cases hE : Even (i+j) <;> cases v <;> cases w <;>
    simp [Tile.Strict, Tile.MemReal, hE] at ht hu ⊢ <;> linarith [ht.2.2.2.2, hu.2.2.2.2]

theorem real_smul_fst (a : ℝ) (x : ℝ × ℝ) : (a • x).1 = a*x.1 := rfl

theorem real_smul_snd (a : ℝ) (x : ℝ × ℝ) : (a • x).2 = a*x.2 := rfl

theorem Tile.region_subset_closure_strict (t : Tile) :
    t.region ⊆ closure {x | t.Strict x} := by
  intro x hx
  apply closure_mono (show openSegment ℝ x t.center ⊆ {x | t.Strict x} from ?_)
    (segment_subset_closure_openSegment (left_mem_segment ℝ x t.center))
  intro y hy
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hy
  have hc := t.center_strict
  rw [t.mem_region_iff] at hx
  obtain ⟨i,j,u⟩ := t
  have hi : a * (i : ℝ) + b * i = i := by linear_combination (i : ℝ) * hab
  have hj : a * (j : ℝ) + b * j = j := by linear_combination (j : ℝ) * hab
  by_cases hE : Even (i+j) <;> cases u <;>
    simp only [Tile.Strict, Tile.MemReal, hE, ite_true, ite_false, Bool.false_eq_true,
      Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, real_smul_fst, real_smul_snd] at hc hx ⊢ <;>
    rcases hc with ⟨h1,h2,h3,h4,h5⟩ <;> rcases hx with ⟨h6,h7,h8,h9,h10⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | nlinarith only [hi, hj, hab, mul_nonneg ha.le (sub_nonneg.mpr h6), mul_pos hb (sub_pos.mpr h1)]
    | nlinarith only [hi, hj, hab, mul_nonneg ha.le (sub_nonneg.mpr h7), mul_pos hb (sub_pos.mpr h2)]
    | nlinarith only [hi, hj, hab, mul_nonneg ha.le (sub_nonneg.mpr h8), mul_pos hb (sub_pos.mpr h3)]
    | nlinarith only [hi, hj, hab, mul_nonneg ha.le (sub_nonneg.mpr h9), mul_pos hb (sub_pos.mpr h4)]
    | nlinarith only [hi, hj, hab, mul_nonneg ha.le (sub_nonneg.mpr h10), mul_pos hb (sub_pos.mpr h5)]

theorem exists_tile_mem (x : ℝ × ℝ) : ∃ t : Tile, x ∈ t.region := by
  let i := ⌊x.1⌋
  let j := ⌊x.2⌋
  have h1 : (i : ℝ) ≤ x.1 := Int.floor_le _
  have h2 : x.1 < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have h3 : (j : ℝ) ≤ x.2 := Int.floor_le _
  have h4 : x.2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases hE : Even (i+j)
  · by_cases h : x.2 - j ≤ x.1 - i
    · exact ⟨⟨i,j,false⟩, (Tile.mem_region_iff _ _).2 (by simp [Tile.MemReal, hE, h,
        h1, h2.le, h3, h4.le])⟩
    · exact ⟨⟨i,j,true⟩, (Tile.mem_region_iff _ _).2 (by simp [Tile.MemReal, hE,
        (le_of_not_ge h), h1, h2.le, h3, h4.le])⟩
  · by_cases h : x.1 - i + (x.2 - j) ≤ 1
    · exact ⟨⟨i,j,false⟩, (Tile.mem_region_iff _ _).2 (by simp [Tile.MemReal, hE, h,
        h1, h2.le, h3, h4.le])⟩
    · exact ⟨⟨i,j,true⟩, (Tile.mem_region_iff _ _).2 (by simp [Tile.MemReal, hE,
        (le_of_not_ge h), h1, h2.le, h3, h4.le])⟩

/-- Candidates for tiles that meet the open ball of radius one about a point. -/
noncomputable def nearby (x : ℝ × ℝ) : Finset Tile :=
  (((Finset.Icc (⌊x.1⌋-2) (⌊x.1⌋+2)).product
    (Finset.Icc (⌊x.2⌋-2) (⌊x.2⌋+2))).product (Finset.univ : Finset Bool)).image
    fun z => ⟨z.1.1, z.1.2, z.2⟩

theorem mem_nearby {x y : ℝ × ℝ} {t : Tile} (hy : y ∈ Metric.ball x 1) (ht : y ∈ t.region) :
    t ∈ nearby x := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hy
  simp only [Real.dist_eq, abs_lt] at hy
  rw [t.mem_region_iff] at ht
  unfold nearby
  refine Finset.mem_image.mpr ⟨((t.i,t.j),t.upper), ?_, by cases t; rfl⟩
  change ((t.i, t.j), t.upper) ∈ (((Finset.Icc (⌊x.1⌋-2) (⌊x.1⌋+2)).product
    (Finset.Icc (⌊x.2⌋-2) (⌊x.2⌋+2))).product (Finset.univ : Finset Bool))
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, Finset.mem_univ _⟩
  all_goals
    have h1 := Int.floor_le x.1
    have h2 := Int.lt_floor_add_one x.1
    have h3 := Int.floor_le x.2
    have h4 := Int.lt_floor_add_one x.2
  all_goals first
    | exact_mod_cast (show (⌊x.1⌋ : ℝ) - 2 ≤ (t.i : ℝ) by linarith [hy.1.1, ht.2.1])
    | exact_mod_cast (show (t.i : ℝ) ≤ (⌊x.1⌋ : ℝ) + 2 by linarith [hy.1.2, ht.1])
    | exact_mod_cast (show (⌊x.2⌋ : ℝ) - 2 ≤ (t.j : ℝ) by linarith [hy.2.1, ht.2.2.2.1])
    | exact_mod_cast (show (t.j : ℝ) ≤ (⌊x.2⌋ : ℝ) + 2 by linarith [hy.2.2, ht.2.2.1])

/-- In a sufficiently small neighborhood of a point, every tile encountered contains the point. -/
theorem local_tiles (x : ℝ × ℝ) :
    ∃ ε > 0, ∀ y ∈ Metric.ball x ε, ∀ t : Tile, y ∈ t.region → x ∈ t.region := by
  classical
  let S := (nearby x).filter (fun t => x ∉ t.region)
  have hc : IsClosed (region S) := isClosed_region S
  have hx : x ∉ region S := by
    intro h
    obtain ⟨t, ht, hx⟩ := (mem_region_iff_exists _ _).1 h
    exact (Finset.mem_filter.1 ht).2 hx
  have hN : (Metric.ball x 1 ∩ (region S)ᶜ) ∈ 𝓝 x :=
    (Metric.isOpen_ball.inter hc.isOpen_compl).mem_nhds ⟨Metric.mem_ball_self zero_lt_one, hx⟩
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨ε, he, ?_⟩
  intro y hy t ht
  have h := hb hy
  by_contra hn
  exact h.2 ((mem_region_iff_exists _ _).2 ⟨t, Finset.mem_filter.2 ⟨mem_nearby h.1 ht, hn⟩, ht⟩)

/-- Every point is interior to a union exactly when all closed tiles incident there are present. -/
theorem interior_region_iff (R : Finset Tile) (x : ℝ × ℝ) :
    x ∈ interior (region R) ↔ ∀ t : Tile, x ∈ t.region → t ∈ R := by
  constructor
  · intro hx t ht
    have hcl := t.region_subset_closure_strict ht
    obtain ⟨y, hy, hys⟩ := mem_closure_iff.1 hcl (interior (region R)) isOpen_interior hx
    obtain ⟨u, hu, hyu⟩ := (mem_region_iff_exists R y).1 (interior_subset hy)
    exact (Tile.strict_unique hys hyu) ▸ hu
  · intro hall
    obtain ⟨ε, he, hb⟩ := local_tiles x
    apply mem_interior_iff_mem_nhds.2
    apply Metric.mem_nhds_iff.2
    refine ⟨ε, he, ?_⟩
    intro y hy
    obtain ⟨t, ht⟩ := exists_tile_mem y
    exact (mem_region_iff_exists _ _).2 ⟨t, hall t (hb y hy t ht), ht⟩

theorem bridgeInterior : BridgeInterior := by
  intro R p
  simp only [interior_region_iff, Tile.lattice_mem_region_iff, IsInteriorPt]

#print axioms bridgeInRoom
#print axioms bridgeInterior

end UnilluminableRooms
