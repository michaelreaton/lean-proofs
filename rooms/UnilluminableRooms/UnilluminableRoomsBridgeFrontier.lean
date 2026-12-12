import UnilluminableRooms.UnilluminableRoomsBridgeConnected

/-! The topological frontier is the union of exposed tiling edges. -/

namespace UnilluminableRooms

open Set Relation

theorem bdry_step {R : Finset Tile} {p q : Pt} (h : IsBdryEdge R p q) : IsStep p q := by
  obtain ⟨hne,t,ht,_⟩ := h
  exact isStep_of_mem ht.2.1 ht.2.2 hne

theorem bdry_of_split_tiles {R : Finset Tile} {t u : Tile} {p q : Pt}
    (ht : t ∈ R) (hu : u ∉ R) (hp : p ∈ t.verts) (hq : q ∈ t.verts)
    (hp' : p ∈ u.verts) (hq' : q ∈ u.verts) (hne : p ≠ q) : IsBdryEdge R p q := by
  obtain ⟨a,b,hab,H⟩ := step_exact_two (isStep_of_mem hp hq hne)
  have ht' := (H t).1 ⟨hp,hq⟩
  have hu' := (H u).1 ⟨hp',hq'⟩
  refine ⟨hne,t,⟨ht,hp,hq⟩,?_⟩
  intro v hv
  have hv' := (H v).1 hv.2
  rcases ht' with rfl | rfl <;> rcases hu' with rfl | rfl <;>
    rcases hv' with rfl | rfl <;> first | rfl | contradiction | exact False.elim (hu hv.1)

theorem open_step_frontier_iff {R : Finset Tile} {p q : Pt} (hs : IsStep p q)
    {x : ℝ × ℝ} (hx : x ∈ openSegment ℝ (toR p) (toR q)) :
    x ∈ frontier (region R) ↔ IsBdryEdge R p q := by
  rw [frontier, (isClosed_region R).closure_eq]
  constructor
  · rintro ⟨hR,hI⟩
    obtain ⟨t,ht,hxt⟩ := (mem_region_iff_exists _ _).1 hR
    rw [interior_region_iff] at hI
    push Not at hI
    obtain ⟨u,hxu,hu⟩ := hI
    have hp := (Tile.open_step_mem_region_iff hs hx t).1 hxt
    have hq := (Tile.open_step_mem_region_iff hs hx u).1 hxu
    exact bdry_of_split_tiles ht hu hp.1 hp.2 hq.1 hq.2 (isStep_ne hs)
  · rintro ⟨hne,t,ht,H⟩
    refine ⟨(mem_region_iff_exists _ _).2
      ⟨t,ht.1,(Tile.open_step_mem_region_iff hs hx t).2 ht.2⟩,?_⟩
    intro hI
    obtain ⟨u,hu,hp,hq⟩ := exists_other_tile ht.2.1 ht.2.2 hne
    have hmem := (interior_region_iff _ _).1 hI u
      ((Tile.open_step_mem_region_iff hs hx u).2 ⟨hp,hq⟩)
    exact hu (H u ⟨hmem,hp,hq⟩)

theorem bdry_segment_subset_frontier {R : Finset Tile} {p q : Pt} (h : IsBdryEdge R p q) :
    segment ℝ (toR p) (toR q) ⊆ frontier (region R) := by
  rw [← closure_openSegment]
  exact closure_minimal (fun x hx => (open_step_frontier_iff (bdry_step h) hx).2 h) isClosed_frontier

private theorem exists_transition {R : Finset Tile} {p : Pt} {t u : Tile}
    (h : ReflTransGen (VertexAdj p) t u) (ht : t ∈ R) (hu : u ∉ R) :
    ∃ a b : Tile, a ∈ R ∧ b ∉ R ∧ VertexAdj p a b := by
  induction h with
  | refl => contradiction
  | @tail a b h hab ih =>
    by_cases ha : a ∈ R
    · exact ⟨a,b,ha,hu,hab⟩
    · exact ih ha

theorem lattice_frontier_iff {R : Finset Tile} {p : Pt} :
    toR p ∈ frontier (region R) ↔ ∃ q, IsBdryEdge R p q := by
  constructor
  · intro h
    rw [frontier,(isClosed_region R).closure_eq] at h
    obtain ⟨t,ht,hxt⟩ := (mem_region_iff_exists _ _).1 h.1
    have hI := h.2
    rw [interior_region_iff] at hI
    push Not at hI
    obtain ⟨u,hxu,hu⟩ := hI
    have hp := (Tile.lattice_mem_region_iff _ _).1 hxt
    have hp' := (Tile.lattice_mem_region_iff _ _).1 hxu
    obtain ⟨a,b,ha,hb,hadj⟩ := exists_transition (vertexStar_connected hp hp') ht hu
    obtain ⟨hpa,hpb,hne,r,s,hrs,hr,hs,hr',hs'⟩ := hadj
    rcases common_vertex_of_shared_edge hne hr hs hr' hs' hrs hpa hpb with rfl | rfl
    · exact ⟨s,bdry_of_split_tiles ha hb hr hs hr' hs' hrs⟩
    · exact ⟨r,bdry_of_split_tiles ha hb hs hr hs' hr' hrs.symm⟩
  · rintro ⟨q,hq⟩
    exact bdry_segment_subset_frontier hq (left_mem_segment ℝ _ _)

theorem frontier_covered_by_edges {R : Finset Tile} {x : ℝ × ℝ}
    (hx : x ∈ frontier (region R)) :
    ∃ p q : Pt, IsBdryEdge R p q ∧ x ∈ segment ℝ (toR p) (toR q) := by
  by_cases h : x ∈ range toR
  · obtain ⟨p,rfl⟩ := h
    obtain ⟨q,hq⟩ := lattice_frontier_iff.1 hx
    exact ⟨p,q,hq,left_mem_segment ℝ _ _⟩
  · rw [frontier,(isClosed_region R).closure_eq] at hx
    obtain ⟨t,ht,hxt⟩ := (mem_region_iff_exists _ _).1 hx.1
    have hI := hx.2
    rw [interior_region_iff] at hI
    push Not at hI
    obtain ⟨u,hxu,hu⟩ := hI
    have htu : t ≠ u := by rintro rfl; contradiction
    obtain ⟨p,q,hs,hsx,hp,hq,hp',hq'⟩ := tiles_meet_in_open_edge hxt hxu htu h
    exact ⟨p,q,bdry_of_split_tiles ht hu hp hq hp' hq' (isStep_ne hs),
      openSegment_subset_segment _ _ _ hsx⟩

/-- A finite set of ordered boundary edges. Both orientations are included. -/
noncomputable def boundaryPairs (R : Finset Tile) : Finset (Pt × Pt) := by
  classical
  exact ((R.biUnion Tile.verts).product (R.biUnion Tile.verts)).filter
    fun e => IsBdryEdge R e.1 e.2

theorem mem_boundaryPairs_iff (R : Finset Tile) (e : Pt × Pt) :
    e ∈ boundaryPairs R ↔ IsBdryEdge R e.1 e.2 := by
  classical
  unfold boundaryPairs
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    obtain ⟨_,t,ht,_⟩ := h
    exact Finset.mem_product.mpr
      ⟨Finset.mem_biUnion.mpr ⟨t,ht.1,ht.2.1⟩,Finset.mem_biUnion.mpr ⟨t,ht.1,ht.2.2⟩⟩

theorem frontier_eq_edges (R : Finset Tile) :
    frontier (region R) = ⋃ e ∈ boundaryPairs R, segment ℝ (toR e.1) (toR e.2) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨p,q,hpq,hx⟩ := frontier_covered_by_edges hx
    exact ⟨(p,q),(mem_boundaryPairs_iff _ _).2 hpq,hx⟩
  · rintro ⟨e,he,hx⟩
    exact bdry_segment_subset_frontier ((mem_boundaryPairs_iff _ _).1 he) hx

/-- A lattice point of a closed tiling edge is one of its endpoints. -/
theorem lattice_mem_step_iff {p q r : Pt} (hs : IsStep p q) :
    toR r ∈ segment ℝ (toR p) (toR q) ↔ r = p ∨ r = q := by
  constructor
  · intro h
    by_contra! hn
    have hop := mem_openSegment_of_ne_left_right
      (fun e => hn.1 (toR_inj' e.symm)) (fun e => hn.2 (toR_inj' e.symm)) h
    exact open_step_not_lattice hs hop ⟨r,rfl⟩
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- Relative interiors of tiling edges do not cross. -/
theorem open_step_inter_eq {p q r s : Pt} (h1 : IsStep p q) (h2 : IsStep r s)
    {x : ℝ × ℝ} (hx : x ∈ openSegment ℝ (toR p) (toR q))
    (hy : x ∈ segment ℝ (toR r) (toR s)) :
    (r = p ∧ s = q) ∨ (r = q ∧ s = p) := by
  have nh := open_step_not_lattice h1 hx
  have hy' := mem_openSegment_of_ne_left_right (fun h => nh ⟨r,h⟩) (fun h => nh ⟨s,h⟩) hy
  obtain ⟨t,u,hne,H⟩ := step_exact_two h1
  have hpq := (H t).2 (Or.inl rfl)
  have hpq' := (H u).2 (Or.inr rfl)
  have ht := (Tile.open_step_mem_region_iff h1 hx t).2 hpq
  have hu := (Tile.open_step_mem_region_iff h1 hx u).2 hpq'
  have hrs := (Tile.open_step_mem_region_iff h2 hy' t).1 ht
  have hrs' := (Tile.open_step_mem_region_iff h2 hy' u).1 hu
  have hr := common_vertex_of_shared_edge hne hpq.1 hpq.2 hpq'.1 hpq'.2 (isStep_ne h1) hrs.1 hrs'.1
  have hs := common_vertex_of_shared_edge hne hpq.1 hpq.2 hpq'.1 hpq'.2 (isStep_ne h1) hrs.2 hrs'.2
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
    first | exact False.elim (isStep_ne h2 rfl) | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩

/-- Distinct unoriented tiling edges meet only at a common endpoint. -/
theorem step_inter_subset_endpoints {p q r s : Pt} (h1 : IsStep p q) (h2 : IsStep r s)
    (hne : ¬ ((p = r ∧ q = s) ∨ (p = s ∧ q = r))) :
    segment ℝ (toR p) (toR q) ∩ segment ℝ (toR r) (toR s) ⊆
      ({toR p,toR q} : Set (ℝ × ℝ)) ∩ {toR r,toR s} := by
  intro x hx
  have hlat : x ∈ range toR := by
    by_contra h
    have hx' := mem_openSegment_of_ne_left_right (fun h' => h ⟨p,h'⟩) (fun h' => h ⟨q,h'⟩) hx.1
    rcases open_step_inter_eq h1 h2 hx' hx.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hne (Or.inl ⟨rfl,rfl⟩)
    · exact hne (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨z,rfl⟩ := hlat
  have hp := lattice_mem_step_iff h1 |>.1 hx.1
  have hq := lattice_mem_step_iff h2 |>.1 hx.2
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  exact ⟨hp.imp (congrArg toR) (congrArg toR),hq.imp (congrArg toR) (congrArg toR)⟩

end UnilluminableRooms
