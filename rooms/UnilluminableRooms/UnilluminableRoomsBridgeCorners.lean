import UnilluminableRooms.UnilluminableRoomsBridgeSimple

/-! Geometric corners occur exactly at the turns of the boundary edge cycle. -/

namespace UnilluminableRooms

open Set NormedSpace

theorem toR_sub (p q : Pt) : toR (p-q) = toR p-toR q := by
  ext <;> simp [toR]

/-- At a lattice vertex only its incident boundary edges are visible in a small ball. -/
theorem local_frontier_at_lattice (R : Finset Tile) (p : Pt) :
    ∃ ε > 0, ∀ y ∈ Metric.ball (toR p) ε,
      y ∈ frontier (region R) ↔
        ∃ q, IsBdryEdge R p q ∧ y ∈ segment ℝ (toR p) (toR q) := by
  obtain ⟨ε,hε,H⟩ := local_segments (boundaryPairs R) (fun e => toR e.1)
    (fun e => toR e.2) (toR p)
  refine ⟨ε,hε,?_⟩
  intro y hy
  constructor
  · intro h
    rw [frontier_eq_edges] at h
    obtain ⟨⟨a,b⟩,he,hp,hy'⟩ := (H y hy).1 h
    have he' := (mem_boundaryPairs_iff R (a,b)).1 he
    rcases (lattice_mem_step_iff (bdry_step he')).1 hp with rfl | rfl
    · exact ⟨b,he',hy'⟩
    · exact ⟨a,he'.symm,by rwa [segment_symm] at hy'⟩
  · rintro ⟨q,hq,hqy⟩
    exact bdry_segment_subset_frontier hq hqy

theorem geomCorner_mem_lattice {R : Finset Tile} {x : Plane}
    (h : IsGeomCorner (frontier (region R)) x) : x ∈ range toR := by
  by_contra hn
  obtain ⟨p,q,hbd,hx⟩ := frontier_covered_by_edges h.1
  have hop := mem_openSegment_of_ne_left_right (fun e => hn ⟨p,e⟩) (fun e => hn ⟨q,e⟩) hx
  obtain ⟨ε,hε,H⟩ := local_segments (boundaryPairs R) (fun e => toR e.1) (fun e => toR e.2) x
  apply h.2
  refine ⟨ε,hε,toR p,toR q,hop,?_⟩
  ext y
  constructor
  · rintro ⟨hyF,hy⟩
    rw [frontier_eq_edges] at hyF
    obtain ⟨⟨a,b⟩,hab,hxa,hya⟩ := (H y hy).1 hyF
    have hE := (mem_boundaryPairs_iff R (a,b)).1 hab
    rcases open_step_inter_eq (bdry_step hbd) (bdry_step hE) hop hxa with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hya,hy⟩
    · exact ⟨by rwa [segment_symm] at hya,hy⟩
  · rintro ⟨hyS,hy⟩
    exact ⟨bdry_segment_subset_frontier hbd hyS,hy⟩

private theorem segment_split_midpoint (a b : Plane) :
    segment ℝ (midpoint ℝ a b) a ∪ segment ℝ (midpoint ℝ a b) b = segment ℝ a b := by
  have hmid : midpoint ℝ a b = (1/2 : ℝ) • a + (1/2 : ℝ) • b := by
    simp [midpoint_eq_smul_add, smul_add, one_div, invOf_eq_inv]
  apply Subset.antisymm
  · have H : Convex ℝ (segment ℝ a b) := convex_segment (𝕜 := ℝ) _ _
    exact union_subset (H.segment_subset (midpoint_mem_segment (𝕜 := ℝ) _ _) (left_mem_segment ℝ _ _))
      (H.segment_subset (midpoint_mem_segment (𝕜 := ℝ) _ _) (right_mem_segment ℝ _ _))
  · rintro x ⟨u,v,hu,hv,hs,rfl⟩
    have hu' : u=1-v := by linarith
    subst u
    by_cases h : v ≤ 1/2
    · left
      refine ⟨2*v,1-2*v,by linarith,by linarith,by ring,?_⟩
      rw [hmid]
      module
    · right
      refine ⟨2*(1-v),2*v-1,by linarith,by linarith,by ring,?_⟩
      rw [hmid]
      module

private theorem midpoint_of_sub_eq_neg {a b x : Plane} (h : b-x = -(a-x)) :
    midpoint ℝ a b = x := by
  have hsum : a+b = x+x := by
    calc
      a+b = ((a-x)+(b-x))+(x+x) := by abel
      _ = x+x := by rw [h,add_neg_cancel,zero_add]
  rw [midpoint_eq_smul_add,hsum,← two_smul ℝ x,smul_smul]
  norm_num

private theorem not_corner_of_opposite {R : Finset Tile} {p q r : Pt}
    (hN : ∀ z, IsBdryEdge R p z ↔ z=q ∨ z=r)
    (hopp : toR r-toR p = -(toR q-toR p)) :
    ¬ IsGeomCorner (frontier (region R)) (toR p) := by
  intro hc
  obtain ⟨ε,hε,H⟩ := local_frontier_at_lattice R p
  have hm := midpoint_of_sub_eq_neg hopp
  apply hc.2
  refine ⟨ε,hε,toR q,toR r,hm ▸ midpoint_mem_openSegment _ _,?_⟩
  ext y
  constructor
  · rintro ⟨hyF,hy⟩
    obtain ⟨z,hz,hzy⟩ := (H y hy).1 hyF
    refine ⟨?_,hy⟩
    rw [← segment_split_midpoint,hm]
    rcases (hN z).1 hz with rfl | rfl
    · exact Or.inl hzy
    · exact Or.inr hzy
  · rintro ⟨hyS,hy⟩
    rw [← segment_split_midpoint,hm] at hyS
    refine ⟨(H y hy).2 ?_,hy⟩
    rcases hyS with h | h
    · exact ⟨q,(hN q).2 (Or.inl rfl),h⟩
    · exact ⟨r,(hN r).2 (Or.inr rfl),h⟩

private theorem opposite_of_straight {R : Finset Tile} {p : Pt}
    (hp : ∃ q, IsBdryEdge R p q) {ε : ℝ} (hε : 0 < ε) {a b : Plane}
    (hx : toR p ∈ openSegment ℝ a b)
    (hEq : frontier (region R) ∩ Metric.ball (toR p) ε =
      segment ℝ a b ∩ Metric.ball (toR p) ε) :
    ∃ w : Pt, IsBdryEdge R p (p+w) ∧ IsBdryEdge R p (p-w) := by
  have hd := localDirections_congr hε hEq
  have hx' := openSegment_subset_segment _ _ _ hx
  have hne : a ≠ b := by
    intro h
    subst b
    have hxa : toR p = a := by simpa [segment_same] using hx'
    obtain ⟨q,hq⟩ := hp
    have hD : toR q-toR p ∈ localDirections (frontier (region R)) (toR p) := by
      rw [boundaryDirections]
      exact ⟨q,hq,rfl⟩
    rw [hd,localDirections_of_segment hx'] at hD
    rcases hD with ⟨hn,_⟩ | ⟨hn,_⟩ <;> exact hn hxa.symm
  obtain ⟨hA,hB,hOpp⟩ := interior_segment_opposite hx hne
  have ha : normalize (a-toR p) ∈ localDirections (segment ℝ a b) (toR p) :=
    endpoint_direction Subset.rfl hx' hA
  have hb : normalize (b-toR p) ∈ localDirections (segment ℝ a b) (toR p) := by
    rw [localDirections_of_segment hx']
    exact Or.inr ⟨hB,rfl⟩
  rw [← hd,boundaryDirections] at ha hb
  obtain ⟨q,hq,hqa⟩ := ha
  obtain ⟨r,hr,hrb⟩ := hb
  have hOpp' : toR q-toR p = -(toR r-toR p) :=
    hqa.trans (hOpp.trans (congrArg Neg.neg hrb.symm))
  refine ⟨q-p,by simpa using hq,?_⟩
  have he : r=p-(q-p) := toR_inj' (by
    rw [toR_sub,toR_sub]
    calc
      toR r = toR p + (toR r-toR p) := by abel
      _ = toR p - (toR q-toR p) := by rw [hOpp']; abel)
  rwa [← he]

theorem geomCorner_toR_iff {R : Finset Tile} (hc : BoundaryIsSimpleCycle R) (p : Pt) :
    IsGeomCorner (frontier (region R)) (toR p) ↔ IsCorner R p := by
  have hp' := lattice_frontier_iff (R := R) (p := p)
  constructor
  · rintro ⟨hp,hflat⟩
    refine ⟨hp'.1 hp,?_⟩
    rintro ⟨w,hq,hr⟩
    have hQR : p+w ≠ p-w := by
      intro he
      have hW : toR (p+w)-toR p = 0 := by
        have hA : toR (p+w) = toR p + toR w := by ext <;> simp [toR]
        have hB := congrArg toR he
        rw [hA,toR_sub] at hB
        have hC : (2 : ℝ) • toR w = 0 := by
          rw [two_smul]
          linear_combination (norm := module) hB
        have hW := (smul_eq_zero.mp hC).resolve_left (by norm_num)
        rw [hA,hW,add_zero,sub_self]
      have H := step_norm_eq_one (bdry_step hq)
      rw [hW,norm_zero] at H
      norm_num at H
    obtain ⟨a,b,hab,H⟩ := boundary_two_neighbors (polygon_of_bdry_cycle hc) (hp'.1 hp)
    have H' : ∀ z, IsBdryEdge R p z ↔ z=p+w ∨ z=p-w := by
      intro z
      have h1 := (H _).1 hq
      have h2 := (H _).1 hr
      constructor
      · intro hz
        have hz' := (H _).1 hz
        grind
      · rintro (rfl | rfl) <;> assumption
    have hA : toR (p+w) = toR p + toR w := by ext <;> simp [toR]
    have hOpp : toR (p-w)-toR p = -(toR (p+w)-toR p) := by
      rw [toR_sub,hA]
      abel
    exact not_corner_of_opposite H' hOpp ⟨hp,hflat⟩
  · rintro ⟨hp,hn⟩
    refine ⟨hp'.2 hp,?_⟩
    rintro ⟨ε,hε,a,b,hx,hEq⟩
    exact hn (opposite_of_straight hp hε hx hEq)

theorem bridgeCorners : BridgeCorners := by
  intro R hR
  ext x
  constructor
  · intro hx
    obtain ⟨p,rfl⟩ := geomCorner_mem_lattice hx
    exact ⟨p,(geomCorner_toR_iff hR.2.2 p).1 hx,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact (geomCorner_toR_iff hR.2.2 p).2 hp

#print axioms bridgeCorners

end UnilluminableRooms
