import UnilluminableRooms.UnilluminableRoomsBridgeFrontier

/-!
Local directions of a finite union of line segments. A direction is represented
by its vector of product norm one, so the two axial directions at a point in
the interior of a segment are opposite unit vectors.
-/

namespace UnilluminableRooms

open Set NormedSpace
open scoped Topology

abbrev Plane := ℝ × ℝ

theorem isClosed_plane_segment (a b : Plane) : IsClosed (segment ℝ a b) := by
  rw [← convexHull_pair]
  exact ((finite_singleton b).insert a).isClosed_convexHull ℝ

noncomputable def localDirections (S : Set Plane) (x : Plane) : Set Plane :=
  {d | ∀ ε > 0, ∃ y ∈ S, y ∈ Metric.ball x ε ∧ y ≠ x ∧ normalize (y-x) = d}

/-- Only the segments incident to a point can meet a sufficiently small ball about it. -/
theorem local_segments {ι : Type*} (I : Finset ι) (a b : ι → Plane) (x : Plane) :
    ∃ ε > 0, ∀ y ∈ Metric.ball x ε,
      (y ∈ (⋃ i ∈ I, segment ℝ (a i) (b i))) ↔
        ∃ i ∈ I, x ∈ segment ℝ (a i) (b i) ∧ y ∈ segment ℝ (a i) (b i) := by
  classical
  let J := I.filter (fun i => x ∉ segment ℝ (a i) (b i))
  let U := ⋃ i ∈ J, segment ℝ (a i) (b i)
  have hU : IsClosed U := isClosed_biUnion_finset (fun _ _ => isClosed_plane_segment _ _)
  have hx : x ∉ U := by
    simp only [U, mem_iUnion, not_exists]
    intro i hi h
    exact (Finset.mem_filter.1 hi).2 h
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.1 (hU.isOpen_compl.mem_nhds hx)
  refine ⟨ε,he,?_⟩
  intro y hy
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i,hi,hyi⟩
    refine ⟨i,hi,?_,hyi⟩
    by_contra h
    exact hb hy (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨hi,h⟩,hyi⟩⟩)
  · rintro ⟨i,hi,_,hyi⟩
    exact ⟨i,hi,hyi⟩

theorem localDirections_congr {S T : Set Plane} {x : Plane} {δ : ℝ} (hδ : 0 < δ)
    (h : S ∩ Metric.ball x δ = T ∩ Metric.ball x δ) :
    localDirections S x = localDirections T x := by
  ext d
  constructor
  · intro hd ε he
    obtain ⟨y,hy,hyb,hne,hdir⟩ := hd (min δ ε) (lt_min hδ he)
    have hyδ := Metric.ball_subset_ball (min_le_left δ ε) hyb
    have hyT : y ∈ T ∩ Metric.ball x δ := h ▸ ⟨hy,hyδ⟩
    exact ⟨y,hyT.1,Metric.ball_subset_ball (min_le_right δ ε) hyb,hne,hdir⟩
  · intro hd ε he
    obtain ⟨y,hy,hyb,hne,hdir⟩ := hd (min δ ε) (lt_min hδ he)
    have hyδ := Metric.ball_subset_ball (min_le_left δ ε) hyb
    have hyS : y ∈ S ∩ Metric.ball x δ := h.symm ▸ ⟨hy,hyδ⟩
    exact ⟨y,hyS.1,Metric.ball_subset_ball (min_le_right δ ε) hyb,hne,hdir⟩

/-- A nonzero vector from one point of a segment to another points toward an endpoint. -/
theorem direction_to_endpoint {a b x y : Plane} (hx : x ∈ segment ℝ a b)
    (hy : y ∈ segment ℝ a b) (hne : y ≠ x) :
    (a ≠ x ∧ normalize (y-x) = normalize (a-x)) ∨
      (b ≠ x ∧ normalize (y-x) = normalize (b-x)) := by
  obtain ⟨u,v,hu,hv,hs,rfl⟩ := hx
  obtain ⟨r,s,hr,hs0,hs1,rfl⟩ := hy
  have hu' : u = 1-v := by linarith
  have hr' : r = 1-s := by linarith
  subst u r
  have hd : (1-s) • a + s • b - ((1-v) • a + v • b) = (s-v) • (b-a) := by module
  have hA : a - ((1-v) • a + v • b) = (-v) • (b-a) := by module
  have hB : b - ((1-v) • a + v • b) = (1-v) • (b-a) := by module
  have hab : b-a ≠ 0 := by
    intro h
    exact hne (sub_eq_zero.mp (by rw [hd,h,smul_zero]))
  rcases lt_trichotomy s v with h | h | h
  · left
    have hV : 0 < v := lt_of_le_of_lt hs0 h
    refine ⟨?_,by rw [hd,hA,normalize_smul_of_neg (by linarith : s-v<0),
      normalize_smul_of_neg (by linarith : -v<0)]⟩
    exact sub_ne_zero.mp (by rw [hA]; exact smul_ne_zero (by linarith) hab)
  · exact False.elim (hne (sub_eq_zero.mp (by rw [hd,h,sub_self,zero_smul])))
  · right
    have hV : 0 < 1-v := by linarith
    refine ⟨?_,by rw [hd,hB,normalize_smul_of_pos (by linarith : 0<s-v),
      normalize_smul_of_pos hV]⟩
    exact sub_ne_zero.mp (by rw [hB]; exact smul_ne_zero hV.ne' hab)

/-- The direction toward a distinct endpoint is attained arbitrarily near the point. -/
theorem endpoint_direction {S : Set Plane} {a b x : Plane} (hS : segment ℝ a b ⊆ S)
    (hx : x ∈ segment ℝ a b) (hne : a ≠ x) : normalize (a-x) ∈ localDirections S x := by
  intro ε he
  have hcl : x ∈ closure (openSegment ℝ x a) := segment_subset_closure_openSegment
    (left_mem_segment ℝ _ _)
  obtain ⟨y,hyb,hy⟩ := mem_closure_iff.1 hcl _ Metric.isOpen_ball (Metric.mem_ball_self he)
  have hsub : segment ℝ x a ⊆ segment ℝ a b :=
    (convex_segment (𝕜 := ℝ) a b).segment_subset hx (left_mem_segment ℝ _ _)
  have hyS := hS (hsub (openSegment_subset_segment _ _ _ hy))
  obtain ⟨u,v,hu,hv,hs,rfl⟩ := hy
  have hdiff : u • x + v • a - x = v • (a-x) := by
    have hu' : u = 1-v := by linarith
    rw [hu']
    module
  refine ⟨_,hyS,hyb,sub_ne_zero.mp ?_,?_⟩
  · rw [hdiff]
    exact smul_ne_zero hv.ne' (sub_ne_zero.mpr hne)
  · rw [hdiff,normalize_smul_of_pos hv]

theorem localDirections_segment_union {ι : Type*} (I : Finset ι) (a b : ι → Plane)
    (x : Plane) :
    localDirections (⋃ i ∈ I, segment ℝ (a i) (b i)) x =
      {d | ∃ i ∈ I, x ∈ segment ℝ (a i) (b i) ∧
        ((a i ≠ x ∧ d = normalize (a i-x)) ∨ (b i ≠ x ∧ d = normalize (b i-x)))} := by
  ext d
  constructor
  · intro hd
    obtain ⟨ε,he,hε⟩ := local_segments I a b x
    obtain ⟨y,hy,hyb,hne,hd⟩ := hd ε he
    obtain ⟨i,hi,hxi,hyi⟩ := (hε y hyb).1 hy
    exact ⟨i,hi,hxi,(direction_to_endpoint hxi hyi hne).imp
      (fun h => ⟨h.1,hd.symm.trans h.2⟩) (fun h => ⟨h.1,hd.symm.trans h.2⟩)⟩
  · rintro ⟨i,hi,hx,⟨hne,rfl⟩ | ⟨hne,rfl⟩⟩
    · exact endpoint_direction (fun y hy => mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨hi,hy⟩⟩) hx hne
    · rw [segment_symm] at hx
      exact endpoint_direction (fun y hy => mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨hi,
        (segment_symm ℝ (b i) (a i)) ▸ hy⟩⟩) hx hne

theorem localDirections_of_segment {a b x : Plane} (hx : x ∈ segment ℝ a b) :
    localDirections (segment ℝ a b) x =
      {d | (a ≠ x ∧ d = normalize (a-x)) ∨ (b ≠ x ∧ d = normalize (b-x))} := by
  ext d
  constructor
  · intro hd
    obtain ⟨y,hy,_,hne,hd⟩ := hd 1 zero_lt_one
    exact (direction_to_endpoint hx hy hne).imp (fun h => ⟨h.1,hd.symm.trans h.2⟩)
      (fun h => ⟨h.1,hd.symm.trans h.2⟩)
  · rintro (⟨hne,rfl⟩ | ⟨hne,rfl⟩)
    · exact endpoint_direction Subset.rfl hx hne
    · rw [segment_symm] at hx ⊢
      exact endpoint_direction Subset.rfl hx hne

theorem interior_segment_opposite {a b x : Plane} (hx : x ∈ openSegment ℝ a b) (hne : a ≠ b) :
    a ≠ x ∧ b ≠ x ∧ normalize (a-x) = -normalize (b-x) := by
  obtain ⟨u,v,hu,hv,hs,rfl⟩ := hx
  have hu' : u = 1-v := by linarith
  subst u
  have hA : a - ((1-v) • a + v • b) = (-v) • (b-a) := by module
  have hB : b - ((1-v) • a + v • b) = (1-v) • (b-a) := by module
  have hab : b-a ≠ 0 := sub_ne_zero.mpr hne.symm
  refine ⟨sub_ne_zero.mp ?_,sub_ne_zero.mp ?_,?_⟩
  · rw [hA]
    exact smul_ne_zero (by linarith) hab
  · rw [hB]
    exact smul_ne_zero (by linarith) hab
  · rw [hA,hB,normalize_smul_of_neg (by linarith : -v<0),
      normalize_smul_of_pos (by linarith : 0<1-v)]

theorem mem_segment_of_same_direction {x a y : Plane} (ha : a ≠ x)
    (h : normalize (y-x) = normalize (a-x)) (hle : ‖y-x‖ ≤ ‖a-x‖) :
    y ∈ segment ℝ x a := by
  let u := ‖y-x‖ / ‖a-x‖
  have ha0 : 0 < ‖a-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha)
  have hu0 : 0 ≤ u := div_nonneg (norm_nonneg _) ha0.le
  have hu1 : u ≤ 1 := (div_le_one ha0).2 hle
  have hdiff : u • (a-x) = y-x := by
    calc
      u • (a-x) = u • (‖a-x‖ • normalize (a-x)) := by rw [norm_smul_normalize]
      _ = ‖y-x‖ • normalize (a-x) := by rw [smul_smul, div_mul_cancel₀ _ ha0.ne']
      _ = y-x := by rw [← h,norm_smul_normalize]
  refine ⟨1-u,u,by linarith,hu0,by ring,?_⟩
  calc
    (1-u) • x + u • a = x + u • (a-x) := by module
    _ = y := by rw [hdiff]; abel

end UnilluminableRooms
