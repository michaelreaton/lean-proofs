import UnilluminableRooms.UnilluminableRoomsBridgePolygon

/-! A simple polygonal frontier and a simple cycle of exposed edges are equivalent. -/

namespace UnilluminableRooms

open Set Relation NormedSpace

theorem step_norm_eq_one {p q : Pt} (h : IsStep p q) : ‖toR q - toR p‖ = 1 := by
  rw [← dist_eq_norm,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  change max |(q.1 : ℝ)-p.1| |(q.2 : ℝ)-p.2| = 1
  rw [← Int.cast_sub,← Int.cast_sub]
  rcases h with ⟨h1,h2 | h2⟩ | ⟨h2,h1 | h1⟩ | ⟨h1 | h1,h2 | h2,_⟩ <;>
    norm_num [h1,h2]

theorem step_normalize {p q : Pt} (h : IsStep p q) :
    normalize (toR q-toR p) = toR q-toR p :=
  normalize_eq_self_of_norm_eq_one (step_norm_eq_one h)

theorem boundaryDirections (R : Finset Tile) (p : Pt) :
    localDirections (frontier (region R)) (toR p) =
      (fun q : Pt => toR q-toR p) '' {q | IsBdryEdge R p q} := by
  rw [frontier_eq_edges,localDirections_segment_union]
  ext d
  constructor
  · rintro ⟨⟨a,b⟩,he,hp,hd⟩
    have hab := (mem_boundaryPairs_iff R (a,b)).1 he
    rcases (lattice_mem_step_iff (bdry_step hab)).1 hp with rfl | rfl
    · rcases hd with ⟨hn,_⟩ | ⟨_,h⟩
      · exact False.elim (hn rfl)
      · exact ⟨b,hab,by simpa [step_normalize (bdry_step hab)] using h.symm⟩
    · rcases hd with ⟨_,h⟩ | ⟨hn,_⟩
      · exact ⟨a,hab.symm,by simpa [step_normalize (bdry_step hab.symm)] using h.symm⟩
      · exact False.elim (hn rfl)
  · rintro ⟨q,hq,rfl⟩
    have hq' : IsBdryEdge R p q := hq
    exact ⟨(p,q),(mem_boundaryPairs_iff R (p,q)).2 hq',left_mem_segment ℝ _ _,
      Or.inr ⟨fun h => hq'.1 (toR_inj' h).symm,(step_normalize (bdry_step hq')).symm⟩⟩

theorem boundary_two_neighbors {R : Finset Tile}
    (hpoly : IsSimpleClosedPolygon (frontier (region R))) {p : Pt}
    (hp : ∃ q, IsBdryEdge R p q) :
    ∃ q r : Pt, q ≠ r ∧ ∀ v, IsBdryEdge R p v ↔ v=q ∨ v=r := by
  obtain ⟨a,b,hab,H⟩ := simplePolygon_two_directions hpoly (lattice_frontier_iff.2 hp)
  rw [boundaryDirections] at H
  have ha : a ∈ (fun q : Pt => toR q-toR p) '' {q | IsBdryEdge R p q} := by rw [H]; simp
  have hb : b ∈ (fun q : Pt => toR q-toR p) '' {q | IsBdryEdge R p q} := by rw [H]; simp
  obtain ⟨q,hq,rfl⟩ := ha
  obtain ⟨r,hr,rfl⟩ := hb
  refine ⟨q,r,fun h => hab (congrArg (fun z : Pt => toR z-toR p) h),?_⟩
  intro v
  constructor
  · intro hv
    have hh : toR v-toR p ∈ (fun q : Pt => toR q-toR p) '' {q | IsBdryEdge R p q} :=
      ⟨v,hv,rfl⟩
    rw [H] at hh
    rcases (show toR v-toR p=toR q-toR p ∨ toR v-toR p=toR r-toR p from hh) with h | h
    · exact Or.inl (toR_inj' (sub_left_inj.mp h))
    · exact Or.inr (toR_inj' (sub_left_inj.mp h))
  · rintro (rfl | rfl) <;> assumption

private theorem boundary_reach_of_meeting {R : Finset Tile} {p a b c d : Pt}
    (hab : IsBdryEdge R a b) (hcd : IsBdryEdge R c d)
    (ha : ReflTransGen (IsBdryEdge R) p a)
    {x : Plane} (hx : x ∈ segment ℝ (toR a) (toR b))
    (hy : x ∈ segment ℝ (toR c) (toR d)) :
    ReflTransGen (IsBdryEdge R) p c := by
  by_cases h : x ∈ range toR
  · obtain ⟨z,rfl⟩ := h
    have h1 := (lattice_mem_step_iff (bdry_step hab)).1 hx
    have h2 := (lattice_mem_step_iff (bdry_step hcd)).1 hy
    have hz : ReflTransGen (IsBdryEdge R) p z := by
      rcases h1 with rfl | rfl
      · exact ha
      · exact ha.tail hab
    rcases h2 with rfl | rfl
    · exact hz
    · exact hz.tail hcd.symm
  · have hx' := mem_openSegment_of_ne_left_right (fun e => h ⟨a,e⟩) (fun e => h ⟨b,e⟩) hx
    rcases open_step_inter_eq (bdry_step hab) (bdry_step hcd) hx' hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ha
    · exact ha.tail hab

/-- Connectedness of the finite frontier implies connectedness of its edge graph. -/
theorem boundary_reach {R : Finset Tile} (hc : IsPreconnected (frontier (region R)))
    {p q : Pt} (hp : ∃ r, IsBdryEdge R p r) (hq : ∃ r, IsBdryEdge R q r) :
    ReflTransGen (IsBdryEdge R) p q := by
  classical
  let reach := ReflTransGen (IsBdryEdge R) p
  let A := (boundaryPairs R).filter (fun e => reach e.1)
  let B := (boundaryPairs R).filter (fun e => ¬ reach e.1)
  let edge := fun e : Pt × Pt => segment ℝ (toR e.1) (toR e.2)
  let U := ⋃ e ∈ A, edge e
  let V := ⋃ e ∈ B, edge e
  have hU : IsClosed U := isClosed_biUnion_finset fun _ _ => isClosed_plane_segment _ _
  have hV : IsClosed V := isClosed_biUnion_finset fun _ _ => isClosed_plane_segment _ _
  have hcov : frontier (region R) ⊆ U ∪ V := by
    intro x hx
    obtain ⟨a,b,hab,hx⟩ := frontier_covered_by_edges hx
    have hm := (mem_boundaryPairs_iff R (a,b)).2 hab
    by_cases ha : reach a
    · exact Or.inl (mem_iUnion.2 ⟨(a,b),mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨hm,ha⟩,hx⟩⟩)
    · exact Or.inr (mem_iUnion.2 ⟨(a,b),mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨hm,ha⟩,hx⟩⟩)
  have hdisj : frontier (region R) ∩ (U ∩ V) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    rintro x ⟨_,hu,hv⟩
    obtain ⟨⟨a,b⟩,ha,hxa⟩ := mem_iUnion₂.1 hu
    obtain ⟨⟨c,d⟩,hb,hxb⟩ := mem_iUnion₂.1 hv
    obtain ⟨ha1,ha2⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb1,hb2⟩ := Finset.mem_filter.1 hb
    exact hb2 (boundary_reach_of_meeting ((mem_boundaryPairs_iff R _).1 ha1)
      ((mem_boundaryPairs_iff R _).1 hb1) ha2 hxa hxb)
  have H := isPreconnected_iff_subset_of_disjoint_closed.1 hc U V hU hV hcov hdisj
  rcases H with h | h
  · obtain ⟨⟨a,b⟩,ha,hx⟩ := mem_iUnion₂.1 (h (lattice_frontier_iff.2 hq))
    obtain ⟨ha1,ha2⟩ := Finset.mem_filter.1 ha
    have hab := (mem_boundaryPairs_iff R _).1 ha1
    rcases (lattice_mem_step_iff (bdry_step hab)).1 hx with rfl | rfl
    · exact ha2
    · exact ha2.tail hab
  · obtain ⟨⟨a,b⟩,hb,hx⟩ := mem_iUnion₂.1 (h (lattice_frontier_iff.2 hp))
    obtain ⟨hb1,hb2⟩ := Finset.mem_filter.1 hb
    have hab := (mem_boundaryPairs_iff R _).1 hb1
    exfalso
    apply hb2
    rcases (lattice_mem_step_iff (bdry_step hab)).1 hx with rfl | rfl
    · exact .refl
    · exact .single hab.symm

def boundaryVertices (R : Finset Tile) : Set Pt := {p | ∃ q, IsBdryEdge R p q}

theorem boundaryVertices_finite (R : Finset Tile) : (boundaryVertices R).Finite := by
  apply (R.biUnion Tile.verts).finite_toSet.subset
  rintro p ⟨q,_,t,ht,_⟩
  exact Finset.mem_biUnion.mpr ⟨t,ht.1,ht.2.1⟩

def boundaryGraph (R : Finset Tile) : SimpleGraph (boundaryVertices R) where
  Adj p q := IsBdryEdge R p.1 q.1
  symm := ⟨fun _ _ h => IsBdryEdge.symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem boundaryGraph_reach_of_chain {R : Finset Tile} {p q : Pt}
    (h : ReflTransGen (IsBdryEdge R) p q) (hp : p ∈ boundaryVertices R)
    (hq : q ∈ boundaryVertices R) : (boundaryGraph R).Reachable ⟨p,hp⟩ ⟨q,hq⟩ := by
  induction h with
  | refl => exact .rfl
  | @tail a b _ hab ih =>
    exact (ih ⟨b,hab⟩).trans
      (show (boundaryGraph R).Adj (⟨a,⟨b,hab⟩⟩ : boundaryVertices R) ⟨b,hq⟩ from hab).reachable

theorem boundaryGraph_reachable {R : Finset Tile} (hc : IsPreconnected (frontier (region R)))
    (p q : boundaryVertices R) : (boundaryGraph R).Reachable p q :=
  boundaryGraph_reach_of_chain (boundary_reach hc p.2 q.2) p.2 q.2

theorem boundaryGraph_isCycles {R : Finset Tile}
    (hpoly : IsSimpleClosedPolygon (frontier (region R))) : (boundaryGraph R).IsCycles := by
  intro p _
  obtain ⟨q,r,hne,H⟩ := boundary_two_neighbors hpoly p.2
  let q' : boundaryVertices R := ⟨q,⟨p.1,((H q).2 (Or.inl rfl)).symm⟩⟩
  let r' : boundaryVertices R := ⟨r,⟨p.1,((H r).2 (Or.inr rfl)).symm⟩⟩
  apply Set.ncard_eq_two.2
  refine ⟨q',r',fun h => hne (congrArg Subtype.val h),?_⟩
  ext v
  change IsBdryEdge R p.1 v.1 ↔ v = q' ∨ v = r'
  rw [H]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext (show v.1 = q'.1 from h))
    · exact Or.inr (Subtype.ext (show v.1 = r'.1 from h))
  · exact Or.imp (congrArg Subtype.val) (congrArg Subtype.val)

private theorem boundaryGraph_neighbor_nonempty {R : Finset Tile} (p : boundaryVertices R) :
    ((boundaryGraph R).neighborSet p).Nonempty := by
  obtain ⟨q,hq⟩ := p.2
  exact ⟨⟨q,⟨p.1,hq.symm⟩⟩,hq⟩

private theorem cycle_walk_sequence {V : Type*} {G : SimpleGraph V} {a : V}
    (w : G.Walk a a) (hw : w.IsCycle) (hspan : ∀ v : V, v ∈ w.support) :
    ∃ (n : ℕ) (v : Fin (n+3) → V), Function.Injective v ∧ Function.Surjective v ∧
      ∀ i, G.Adj (v i) (v (i+1)) := by
  let n := w.length-3
  have hlen : n+3 = w.length := by dsimp [n]; have := hw.three_le_length; omega
  let v : Fin (n+3) → V := fun i => w.getVert i.val
  refine ⟨n,v,?_,?_,?_⟩
  · intro i j hij
    apply Fin.ext
    exact hw.getVert_injOn' (by change i.val ≤ w.length-1; omega)
      (by change j.val ≤ w.length-1; omega) hij
  · intro u
    obtain ⟨m,hm,hm'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 (hspan u)
    by_cases h : m < w.length
    · exact ⟨⟨m,by omega⟩,hm⟩
    · have he : m = w.length := by omega
      exact ⟨0,by simpa [v,he] using hm⟩
  · intro i
    have hadj := w.adj_getVert_succ (show i.val < w.length by omega)
    change G.Adj (w.getVert i.val) (w.getVert (i+1).val)
    have hv : (i+1).val = (i.val+1) % (n+3) := by simp [Fin.val_add]
    by_cases h : i.val+1 < n+3
    · rwa [hv,Nat.mod_eq_of_lt h]
    · have he : i.val+1 = n+3 := by omega
      rw [hv,he,Nat.mod_self,SimpleGraph.Walk.getVert_zero]
      rwa [he.trans hlen,SimpleGraph.Walk.getVert_length] at hadj

theorem bdry_cycle_of_polygon {R : Finset Tile}
    (hpoly : IsSimpleClosedPolygon (frontier (region R))) : BoundaryIsSimpleCycle R := by
  classical
  let G := boundaryGraph R
  letI : Finite (boundaryVertices R) := finite_coe_iff.mpr (boundaryVertices_finite R)
  have hfront : (frontier (region R)).Nonempty := by
    obtain ⟨n,w,_,hw,_⟩ := hpoly
    exact ⟨w 0,hw.symm ▸ mem_iUnion.2 ⟨0,left_mem_segment ℝ _ _⟩⟩
  obtain ⟨x,hx⟩ := hfront
  obtain ⟨p,q,hpq,_⟩ := frontier_covered_by_edges hx
  let a : boundaryVertices R := ⟨p,⟨q,hpq⟩⟩
  let c := G.connectedComponentMk a
  have hc : a ∈ c.supp := rfl
  have hcyc : G.IsCycles := boundaryGraph_isCycles hpoly
  obtain ⟨w,hw,hspan⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    hc (boundaryGraph_neighbor_nonempty a)
  have hspan' : ∀ v : boundaryVertices R, v ∈ w.support := by
    intro v
    rw [← w.mem_verts_toSubgraph,hspan]
    exact SimpleGraph.ConnectedComponent.sound (boundaryGraph_reachable (simplePolygon_preconnected hpoly) v a)
  obtain ⟨n,v,hinj,hsurj,hsucc⟩ := cycle_walk_sequence w hw hspan'
  refine ⟨n,fun i => (v i).1,fun i j h => hinj (Subtype.ext h),?_⟩
  intro b d
  constructor
  · intro hbd
    let b' : boundaryVertices R := ⟨b,⟨d,hbd⟩⟩
    let d' : boundaryVertices R := ⟨d,⟨b,hbd.symm⟩⟩
    obtain ⟨i,hi⟩ := hsurj b'
    have h1 : G.Adj (v i) (v (i+1)) := hsucc i
    have h2 : G.Adj (v i) (v (i-1)) := by simpa using (hsucc (i-1)).symm
    have hd : G.Adj (v i) d' := hi.symm ▸ hbd
    by_cases h : d' = v (i+1)
    · exact ⟨i,Or.inl ⟨congrArg Subtype.val hi,congrArg Subtype.val h.symm⟩⟩
    · have hn : v (i+1) ≠ v (i-1) := fun e => fin_prev_ne_next i (hinj e).symm
      have he := (hcyc.existsUnique_ne_adj h1).unique ⟨fun e => h e.symm,hd⟩ ⟨hn,h2⟩
      refine ⟨i-1,Or.inr ⟨congrArg Subtype.val he.symm,?_⟩⟩
      simpa using (congrArg Subtype.val hi)
  · rintro ⟨i,⟨hb,hd⟩ | ⟨hd,hb⟩⟩
    · exact hb ▸ hd ▸ hsucc i
    · exact hd ▸ hb ▸ (hsucc i).symm

theorem bridgeSimple : BridgeSimple := by
  intro R _ _
  exact ⟨bdry_cycle_of_polygon,polygon_of_bdry_cycle⟩

#print axioms bridgeSimple

end UnilluminableRooms
