import Pentagulation.PentagulationStatement

/-!
# Proper facial intersections of three-connected sphere maps

For a `SphereMap` whose graph is three-connected, two distinct faces that
share two distinct vertices contain them at consecutive positions.  This is the
combinatorial form of "the intersection of two face boundaries is empty, a
vertex or an edge".

The proof is a discrete Jordan curve argument.  Over `ZMod 2`, the radial
complex has the vertices and faces as nodes, the darts as corners, and the
undirected edges as quadrilateral cells.  Euler's identity in `SphereMap`
forces the corner cycle space to be spanned by the edge cells.  A four-corner
cycle through the two shared vertices and the two faces then yields a side
function on edges, which is constant on the graph with the two shared vertices
removed, but differs on the two neighbours of one shared vertex along a face.
-/

namespace Pentagulation

open Module Matrix

variable {n p v : ℕ}

/-- The face containing a dart: `none` is the marked face. -/
def dartFace : Dart n p → Option (Fin p) := Sum.elim (fun _ => none) (fun x => some x.1)

@[simp] theorem dartFace_faceNext (d : Dart n p) : dartFace (faceNext n p d) = dartFace d := by
  rcases d with i | ⟨f, i⟩ <;> rfl

@[simp] theorem dartFace_faceNext_symm (d : Dart n p) :
    dartFace ((faceNext n p).symm d) = dartFace d := by
  conv_rhs => rw [← (faceNext n p).apply_symm_apply d]
  rw [dartFace_faceNext]

variable (n p) in
/-- The corner coboundary of an edge function. -/
def shiftMap : (Dart n p → ZMod 2) →ₗ[ZMod 2] (Dart n p → ZMod 2) where
  toFun y c := y c + y ((faceNext n p).symm c)
  map_add' x y := by ext d; simp only [Pi.add_apply]; ring
  map_smul' c x := by ext d; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

namespace SphereMap

variable (M : SphereMap n p v)

/-- Two darts of one face with the same tail are equal. -/
theorem eq_of_face_tail {d e : Dart n p} (hf : dartFace d = dartFace e)
    (ht : M.tail d = M.tail e) : d = e := by
  rcases d with i | ⟨f, i⟩ <;> rcases e with j | ⟨g, j⟩
  · exact congrArg Sum.inl (M.boundary_simple ht)
  · exact absurd hf (by simp [dartFace])
  · exact absurd hf (by simp [dartFace])
  · have hfg : f = g := by simpa [dartFace] using hf
    subst hfg
    exact congrArg Sum.inr (Prod.ext rfl (M.pentagons_simple f ht))

theorem tail_faceNext (d : Dart n p) : M.tail (faceNext n p d) = M.tail (M.reverse d) :=
  M.facial_step d

theorem reverse_reverse (d : Dart n p) : M.reverse (M.reverse d) = d :=
  M.reverse_involutive d

include M in
theorem faceNext_ne (d : Dart n p) : faceNext n p d ≠ d := by
  intro h
  have := M.tail_faceNext d
  rw [h] at this
  exact M.endpoints_ne d this

include M in
theorem faceNext_symm_ne (d : Dart n p) : (faceNext n p).symm d ≠ d := by
  intro h
  apply M.faceNext_ne ((faceNext n p).symm d)
  rw [Equiv.apply_symm_apply, h]

theorem reverse_ne (d : Dart n p) : M.reverse d ≠ d := by
  intro h
  apply M.endpoints_ne d
  rw [h]

/-- The rotation `faceNext ∘ reverse` fixes tails. -/
theorem tail_rot (d : Dart n p) : M.tail (faceNext n p (M.reverse d)) = M.tail d := by
  rw [M.tail_faceNext, M.reverse_reverse]

/-- The graph of a three-connected map is connected. -/
theorem graph_connected (h : ThreeConnected M.graph) : M.graph.Connected := by
  have hc := h.2 ∅ (by simp)
  have hv : 0 < v := by have := h.1; omega
  have : Nonempty (Fin v) := ⟨⟨0, hv⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨w⟩ := hc.preconnected ⟨a, by simp⟩ ⟨b, by simp⟩
  exact ⟨(w.map (SimpleGraph.Embedding.induce _).toHom)⟩

/-- A vertex function that is constant across every dart is constant. -/
theorem const_of_dart {α : Type*} (hconn : M.graph.Connected) (g : Fin v → α)
    (hg : ∀ d, g (M.tail (M.reverse d)) = g (M.tail d)) (a b : Fin v) : g a = g b := by
  obtain ⟨w⟩ := hconn.preconnected a b
  induction w with
  | nil => rfl
  | cons hadj _ ih =>
    obtain ⟨d, hd, hd'⟩ := hadj
    rw [← ih, ← hd, ← hd', hg]

/-- A dart function invariant under the rotation is a function of the tail. -/
theorem eq_of_rot_invariant {α : Type*} (y : Dart n p → α)
    (hy : ∀ d, y (faceNext n p (M.reverse d)) = y d) {d e : Dart n p}
    (h : M.tail d = M.tail e) : y d = y e := by
  obtain ⟨k, hk⟩ := M.vertex_orbit d e h
  rw [← hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [Function.comp_apply, hy]

/-! ## The radial complex over `ZMod 2` -/

/-- Corner–node incidence: a dart is incident with its tail and its face. -/
def incidence : Matrix (Fin v ⊕ Option (Fin p)) (Dart n p) (ZMod 2) :=
  fun x d => match x with
    | Sum.inl u => if M.tail d = u then 1 else 0
    | Sum.inr f => if dartFace d = f then 1 else 0

/-- The edge-doubling map `x ↦ x + x ∘ reverse`. -/
def edgeMap : (Dart n p → ZMod 2) →ₗ[ZMod 2] (Dart n p → ZMod 2) where
  toFun x d := x d + x (M.reverse d)
  map_add' x y := by ext d; simp only [Pi.add_apply]; ring
  map_smul' c x := by ext d; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring


theorem two_eq_zero (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

theorem incidence_mulVec_inl (z : Dart n p → ZMod 2) (u : Fin v) :
    (M.incidence *ᵥ z) (Sum.inl u) = ∑ d, if M.tail d = u then z d else 0 := by
  simp only [Matrix.mulVec, dotProduct, incidence]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

theorem incidence_mulVec_inr (z : Dart n p → ZMod 2) (f : Option (Fin p)) :
    (M.incidence *ᵥ z) (Sum.inr f) = ∑ d, if dartFace d = f then z d else 0 := by
  simp only [Matrix.mulVec, dotProduct, incidence]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/-- Edge cells are cycles of the radial complex. -/
theorem incidence_shift_edge (x : Dart n p → ZMod 2) :
    M.incidence *ᵥ (shiftMap n p (M.edgeMap x)) = 0 := by
  set y := M.edgeMap x with hy
  have hrev : ∀ d, y (M.reverse d) = y d := by
    intro d
    simp only [hy, edgeMap, LinearMap.coe_mk, AddHom.coe_mk, M.reverse_reverse]
    ring
  funext node
  rcases node with u | f
  · rw [incidence_mulVec_inl]
    simp only [shiftMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have h1 : (∑ c, if M.tail c = u then y ((faceNext n p).symm c) else 0) =
        ∑ c, if M.tail c = u then y c else 0 := by
      rw [← Equiv.sum_comp (faceNext n p)]
      simp only [Equiv.symm_apply_apply, M.tail_faceNext]
      rw [← Equiv.sum_comp M.reverse]
      simp only [M.reverse_reverse, hrev]
    have h2 : (∑ c, if M.tail c = u then y c + y ((faceNext n p).symm c) else 0) =
        (∑ c, if M.tail c = u then y c else 0) +
          ∑ c, if M.tail c = u then y ((faceNext n p).symm c) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp
    rw [h2, h1, two_eq_zero]
  · rw [incidence_mulVec_inr]
    simp only [shiftMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have h1 : (∑ c, if dartFace c = f then y ((faceNext n p).symm c) else 0) =
        ∑ c, if dartFace c = f then y c else 0 := by
      rw [← Equiv.sum_comp (faceNext n p)]
      simp only [Equiv.symm_apply_apply, dartFace_faceNext]
    have h2 : (∑ c, if dartFace c = f then y c + y ((faceNext n p).symm c) else 0) =
        (∑ c, if dartFace c = f then y c else 0) +
          ∑ c, if dartFace c = f then y ((faceNext n p).symm c) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp
    rw [h2, h1, two_eq_zero]

/-- Corner cycles: the kernel of the incidence map. -/
abbrev cycles : Submodule (ZMod 2) (Dart n p → ZMod 2) :=
  LinearMap.ker M.incidence.mulVecLin

/-- Boundaries of edge cells. -/
abbrev cellBoundaries : Submodule (ZMod 2) (Dart n p → ZMod 2) :=
  LinearMap.range (shiftMap n p ∘ₗ M.edgeMap)

theorem cellBoundaries_le : M.cellBoundaries ≤ M.cycles := by
  rintro _ ⟨x, rfl⟩
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, LinearMap.coe_comp,
    Function.comp_apply]
  exact M.incidence_shift_edge x


theorem card_dart : Fintype.card (Dart n p) = n + 5 * p := by
  simp [Dart, mul_comm]

/-- The constant functions. -/
abbrev constants (α : Type*) [Fintype α] : Submodule (ZMod 2) (α → ZMod 2) :=
  Submodule.span (ZMod 2) {fun _ => 1}

theorem finrank_constants_le (α : Type*) [Fintype α] : finrank (ZMod 2) (constants α) ≤ 1 := by
  have := finrank_span_le_card (R := ZMod 2) ({fun _ => (1 : ZMod 2)} : Set (α → ZMod 2))
  simpa using this

theorem mem_constants {α : Type*} [Fintype α] (y : α → ZMod 2) (a : α) (h : ∀ b, y b = y a) :
    y ∈ constants α := by
  have : y = y a • (fun _ => (1 : ZMod 2)) := by
    funext b; simp [h b]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- The transposed incidence map has only constant kernel. -/
theorem ker_transpose_le (h : ThreeConnected M.graph) (hn : 0 < n) :
    LinearMap.ker M.incidence.transpose.mulVecLin ≤ constants (Fin v ⊕ Option (Fin p)) := by
  intro y hy
  have hv : 0 < v := by have := h.1; omega
  have hval : ∀ d, y (Sum.inl (M.tail d)) = y (Sum.inr (dartFace d)) := by
    intro d
    have h0 := congrFun (show M.incidence.transpose *ᵥ y = 0 from hy) d
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      incidence, Pi.zero_apply] at h0
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at h0
    have := two_eq_zero (y (Sum.inr (dartFace d)))
    calc y (Sum.inl (M.tail d)) = y (Sum.inl (M.tail d)) + 0 := by ring
      _ = y (Sum.inl (M.tail d)) + (y (Sum.inr (dartFace d)) + y (Sum.inr (dartFace d))) := by
        rw [this]
      _ = (y (Sum.inl (M.tail d)) + y (Sum.inr (dartFace d))) + y (Sum.inr (dartFace d)) := by
        ring
      _ = y (Sum.inr (dartFace d)) := by rw [h0]; ring
  have hconst : ∀ a b : Fin v, y (Sum.inl a) = y (Sum.inl b) := by
    apply M.const_of_dart (M.graph_connected h) (fun u => y (Sum.inl u))
    intro d
    rw [← M.tail_faceNext, hval, hval, dartFace_faceNext]
  apply mem_constants y (Sum.inl ⟨0, hv⟩)
  rintro (u | f)
  · exact hconst u _
  · cases f with
    | none =>
      rw [show (none : Option (Fin p)) = dartFace (Sum.inl ⟨0, hn⟩ : Dart n p) from rfl,
        ← hval]
      exact hconst _ _
    | some f =>
      rw [show (some f : Option (Fin p)) = dartFace (Sum.inr (f, 0) : Dart n p) from rfl,
        ← hval]
      exact hconst _ _

/-- Kernel bound for the corner cycles. -/
theorem finrank_cycles_le (h : ThreeConnected M.graph) (hn : 0 < n) :
    finrank (ZMod 2) M.cycles + (v + (p + 1)) ≤ n + 5 * p + 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker M.incidence.mulVecLin
  have hrnT := LinearMap.finrank_range_add_finrank_ker M.incidence.transpose.mulVecLin
  have hrank : finrank (ZMod 2) (LinearMap.range M.incidence.transpose.mulVecLin) =
      finrank (ZMod 2) (LinearMap.range M.incidence.mulVecLin) := by
    have := Matrix.rank_transpose M.incidence
    simpa [Matrix.rank] using this
  have hkerT : finrank (ZMod 2) (LinearMap.ker M.incidence.transpose.mulVecLin) ≤ 1 :=
    (Submodule.finrank_mono (M.ker_transpose_le h hn)).trans (finrank_constants_le _)
  rw [Module.finrank_fintype_fun_eq_card, card_dart] at hrn
  rw [Module.finrank_fintype_fun_eq_card] at hrnT
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option] at hrnT
  show finrank (ZMod 2) (LinearMap.ker M.incidence.mulVecLin) + _ ≤ _
  omega

/-- The doubled edge functions have at least half the dimension. -/
theorem finrank_edgeMap_range :
    n + 5 * p ≤ 2 * finrank (ZMod 2) (LinearMap.range M.edgeMap) := by
  classical
  have hrn := LinearMap.finrank_range_add_finrank_ker M.edgeMap
  rw [Module.finrank_fintype_fun_eq_card, card_dart] at hrn
  have hle : LinearMap.ker M.edgeMap ≤ LinearMap.range M.edgeMap := by
    intro y hy
    have hy' : ∀ d, y (M.reverse d) = y d := by
      intro d
      have := congrFun (show M.edgeMap y = 0 from hy) d
      simp only [edgeMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      have h2 := two_eq_zero (y d)
      calc y (M.reverse d) = (y d + y (M.reverse d)) + y d := by
            rw [add_comm (y d), add_assoc, h2, add_zero]
        _ = y d := by rw [this, zero_add]
    let o := Fintype.equivFin (Dart n p)
    refine ⟨fun d => if o d < o (M.reverse d) then y d else 0, ?_⟩
    funext d
    simp only [edgeMap, LinearMap.coe_mk, AddHom.coe_mk, M.reverse_reverse]
    have hne : o d ≠ o (M.reverse d) := fun he => M.reverse_ne d (o.injective he).symm
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le), add_zero]
    · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt, zero_add, hy']
  have := Submodule.finrank_mono hle
  omega

/-- Shift-invariant doubled edge functions are constant. -/
theorem shift_ker_le (h : ThreeConnected M.graph) :
    (LinearMap.ker ((shiftMap n p).domRestrict (LinearMap.range M.edgeMap))).map
      (LinearMap.range M.edgeMap).subtype ≤ constants (Dart n p) := by
  rintro z ⟨⟨y, hyr⟩, hy, rfl⟩
  have hv : 0 < v := by have := h.1; omega
  have hy : (shiftMap n p) y = 0 := LinearMap.mem_ker.mp hy
  obtain ⟨x, rfl⟩ := hyr
  show M.edgeMap x ∈ _
  set w := M.edgeMap x with hw
  have hrev : ∀ d, w (M.reverse d) = w d := by
    intro d
    simp only [hw, edgeMap, LinearMap.coe_mk, AddHom.coe_mk, M.reverse_reverse]
    ring
  have hshift : ∀ c, w c = w ((faceNext n p).symm c) := by
    intro c
    have := congrFun hy c
    simp only [shiftMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    have h2 := two_eq_zero (w ((faceNext n p).symm c))
    calc w c = (w c + w ((faceNext n p).symm c)) + w ((faceNext n p).symm c) := by
          rw [add_assoc, h2, add_zero]
      _ = w ((faceNext n p).symm c) := by rw [this, zero_add]
  have hrot : ∀ d, w (faceNext n p (M.reverse d)) = w d := by
    intro d
    rw [hshift, Equiv.symm_apply_apply, hrev]
  -- `w` is a function of the tail, constant across darts.
  have htail : ∀ d e, M.tail d = M.tail e → w d = w e :=
    fun d e h => M.eq_of_rot_invariant w hrot h
  obtain ⟨d0⟩ : Nonempty (Dart n p) := by
    obtain ⟨d, -⟩ := M.tail_surjective ⟨0, hv⟩
    exact ⟨d⟩
  apply mem_constants (w : Dart n p → ZMod 2) d0
  intro b
  let g : Fin v → ZMod 2 := fun u => w (Function.surjInv M.tail_surjective u)
  have hgw : ∀ d, g (M.tail d) = w d := fun d =>
    htail _ _ (Function.surjInv_eq M.tail_surjective (M.tail d))
  have hg := M.const_of_dart (M.graph_connected h) g
    (fun d => by rw [hgw, hgw, hrev]) (M.tail b) (M.tail d0)
  rwa [hgw, hgw] at hg

theorem finrank_cellBoundaries (h : ThreeConnected M.graph) :
    n + 5 * p ≤ 2 * finrank (ZMod 2) M.cellBoundaries + 2 := by
  have h1 := M.finrank_edgeMap_range
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((shiftMap n p).domRestrict (LinearMap.range M.edgeMap))
  have hrange : LinearMap.range ((shiftMap n p).domRestrict (LinearMap.range M.edgeMap)) =
      M.cellBoundaries := by
    rw [LinearMap.range_domRestrict]
    show _ = LinearMap.range ((shiftMap n p) ∘ₗ M.edgeMap)
    rw [LinearMap.range_comp]
  have hker : finrank (ZMod 2)
      (LinearMap.ker ((shiftMap n p).domRestrict (LinearMap.range M.edgeMap))) ≤ 1 := by
    rw [← Submodule.finrank_map_subtype_eq]
    exact (Submodule.finrank_mono (M.shift_ker_le h)).trans (finrank_constants_le _)
  rw [hrange] at hrn
  omega

/-- Every corner cycle bounds: the radial complex has no first homology. -/
theorem cycles_eq (h : ThreeConnected M.graph) (hn : 0 < n) :
    M.cellBoundaries = M.cycles := by
  apply Submodule.eq_of_le_of_finrank_le M.cellBoundaries_le
  have h1 := M.finrank_cycles_le h hn
  have h2 := M.finrank_cellBoundaries h
  have he := M.euler
  omega

/-- A corner cycle has a side function on edges that flips exactly at its corners. -/
theorem side_function (h : ThreeConnected M.graph) (hn : 0 < n) (z : Dart n p → ZMod 2)
    (hz : M.incidence *ᵥ z = 0) :
    ∃ y : Dart n p → ZMod 2, (∀ d, y (M.reverse d) = y d) ∧
      ∀ c, z c = y c + y ((faceNext n p).symm c) := by
  have hmem : z ∈ M.cycles := by
    simpa [LinearMap.mem_ker] using hz
  rw [← M.cycles_eq h hn] at hmem
  obtain ⟨x, rfl⟩ := hmem
  refine ⟨M.edgeMap x, ?_, ?_⟩
  · intro d
    simp only [edgeMap, LinearMap.coe_mk, AddHom.coe_mk, M.reverse_reverse]
    ring
  · intro c
    rfl


/-- Rotation invariance at one vertex makes a dart function constant there. -/
theorem eq_of_rot_invariant_at {α : Type*} (y : Dart n p → α) (x : Fin v)
    (hy : ∀ d, M.tail d = x → y (faceNext n p (M.reverse d)) = y d) {d e : Dart n p}
    (hd : M.tail d = x) (h : M.tail d = M.tail e) : y d = y e := by
  obtain ⟨k, hk⟩ := M.vertex_orbit d e h
  rw [← hk]
  clear hk
  have key : ∀ k, M.tail (((faceNext n p) ∘ M.reverse)^[k] d) = x ∧
      y (((faceNext n p) ∘ M.reverse)^[k] d) = y d := by
    intro k
    induction k with
    | zero => exact ⟨hd, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [Function.comp_apply]
      exact ⟨by rw [M.tail_rot, ih.1], by rw [hy _ ih.1, ih.2]⟩
  exact (key k).2.symm

/-- **Proper facial intersection.** In a three-connected sphere map, if two
distinct faces both contain two distinct vertices, then these vertices are
consecutive on the first face. -/
theorem consecutive_of_shared (h : ThreeConnected M.graph) (hn : 0 < n)
    {a b a' b' : Dart n p} (hab : dartFace a = dartFace b)
    (ha'b' : dartFace a' = dartFace b') (hff : dartFace a ≠ dartFace a') (hne : a ≠ b)
    (h1 : M.tail a = M.tail a') (h2 : M.tail b = M.tail b') :
    faceNext n p a = b ∨ faceNext n p b = a := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hfa, hfb⟩ := hcon
  have huw : M.tail a ≠ M.tail b := fun e => hne (M.eq_of_face_tail hab e)
  have haa' : a ≠ a' := fun e => hff (by rw [e])
  have hab' : a ≠ b' := fun e => hff (by rw [e, ha'b'])
  have hba' : b ≠ a' := fun e => hff (by rw [hab, e])
  have hbb' : b ≠ b' := fun e => hff (by rw [hab, e, ha'b'])
  let z : Dart n p → ZMod 2 :=
    Pi.single a 1 + Pi.single b 1 + Pi.single a' 1 + Pi.single b' 1
  have hzval : ∀ c, z c = (if c = a then 1 else 0) + (if c = b then 1 else 0) +
      (if c = a' then 1 else 0) + (if c = b' then 1 else 0) := by
    intro c
    simp only [z, Pi.add_apply, Pi.single_apply]
  have hz : M.incidence *ᵥ z = 0 := by
    funext node
    have hlin : M.incidence *ᵥ z = M.incidence *ᵥ Pi.single a 1 + M.incidence *ᵥ Pi.single b 1 +
        M.incidence *ᵥ Pi.single a' 1 + M.incidence *ᵥ Pi.single b' 1 := by
      simp only [z, Matrix.mulVec_add]
    rw [hlin]
    simp only [Pi.add_apply, Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
    rcases node with x | f
    · simp only [incidence]
      rw [← h1, ← h2]
      split_ifs <;> decide
    · simp only [incidence]
      rw [← ha'b', ← hab]
      split_ifs <;> decide
  obtain ⟨y, hyrev, hyz⟩ := M.side_function h hn z hz
  -- the side is constant around each vertex other than the two shared ones
  have hloc : ∀ x, x ≠ M.tail a → x ≠ M.tail b → ∀ d, M.tail d = x →
      y (faceNext n p (M.reverse d)) = y d := by
    intro x hxu hxw d hd
    have hc : M.tail (faceNext n p (M.reverse d)) = x := by rw [M.tail_rot, hd]
    have hz0 : z (faceNext n p (M.reverse d)) = 0 := by
      rw [hzval]
      have e1 : faceNext n p (M.reverse d) ≠ a := fun e => hxu (by rw [← hc, e])
      have e2 : faceNext n p (M.reverse d) ≠ b := fun e => hxw (by rw [← hc, e])
      have e3 : faceNext n p (M.reverse d) ≠ a' := fun e => hxu (by rw [← hc, e, h1])
      have e4 : faceNext n p (M.reverse d) ≠ b' := fun e => hxw (by rw [← hc, e, h2])
      simp [e1, e2, e3, e4]
    have := hyz (faceNext n p (M.reverse d))
    rw [hz0, Equiv.symm_apply_apply, hyrev] at this
    have h2' := two_eq_zero (y d)
    calc y (faceNext n p (M.reverse d))
        = (y (faceNext n p (M.reverse d)) + y d) + y d := by rw [add_assoc, h2', add_zero]
      _ = y d := by rw [← this, zero_add]
  -- side function on surviving vertices
  let R : Finset (Fin v) := {M.tail a, M.tail b}
  let side : Fin v → ZMod 2 := fun x => y (Function.surjInv M.tail_surjective x)
  have hside : ∀ d, M.tail d ∉ R → side (M.tail d) = y d := by
    intro d hd
    have hxu : M.tail d ≠ M.tail a := fun e => hd (by simp [R, e])
    have hxw : M.tail d ≠ M.tail b := fun e => hd (by simp [R, e])
    have hs := Function.surjInv_eq M.tail_surjective (M.tail d)
    exact M.eq_of_rot_invariant_at y (M.tail d) (hloc _ hxu hxw) hs hs
  have hR : R.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hconn := h.2 R hR
  have hreach : ∀ x x' : {x : Fin v // x ∈ {x | x ∉ R}},
      (M.graph.induce {x | x ∉ R}).Reachable x x' → side x = side x' := by
    intro x x' ⟨w⟩
    induction w with
    | nil => rfl
    | @cons u0 u1 u2 hadj _ ih =>
      rw [← ih]
      obtain ⟨d, hd, hd'⟩ := (SimpleGraph.comap_adj).mp hadj
      simp only [Function.Embedding.coe_subtype] at hd hd'
      have m0 : M.tail d ∉ R := by rw [hd]; exact u0.2
      have m1 : M.tail (M.reverse d) ∉ R := by rw [hd']; exact u1.2
      rw [← hd, ← hd', hside d m0, hside _ m1, hyrev]
  have na : faceNext n p a ≠ a := M.faceNext_ne a
  have nb : (faceNext n p).symm a ≠ a := M.faceNext_symm_ne a
  have m1 : M.tail (faceNext n p a) ∉ R := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun e => na (M.eq_of_face_tail (by simp) e), fun e => hfa (M.eq_of_face_tail
      (by rw [dartFace_faceNext, hab]) e)⟩
  have m2 : M.tail ((faceNext n p).symm a) ∉ R := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun e => nb (M.eq_of_face_tail (by simp) e), fun e => hfb ?_⟩
    have := M.eq_of_face_tail (by rw [dartFace_faceNext_symm, hab]) e
    rw [← this, Equiv.apply_symm_apply]
  have hsame := hreach ⟨_, m1⟩ ⟨_, m2⟩ (hconn.preconnected _ _)
  simp only at hsame
  rw [hside _ m1, hside _ m2] at hsame
  have hz1 : z (faceNext n p a) = 0 := by
    rw [hzval]
    have e3 : faceNext n p a ≠ a' := fun e => hff (by rw [← e, dartFace_faceNext])
    have e4 : faceNext n p a ≠ b' := fun e => hff (by rw [ha'b', ← e, dartFace_faceNext])
    simp [na, hfa, e3, e4]
  have hz2 : z a = 1 := by
    rw [hzval]
    simp [hne, haa', hab']
  have k1 := hyz (faceNext n p a)
  rw [hz1, Equiv.symm_apply_apply, hsame] at k1
  have k2 := hyz a
  rw [hz2] at k2
  have : (1 : ZMod 2) = 0 := by rw [k2, add_comm, ← k1]
  exact absurd this (by decide)

/-- The opened-fan premise: a pentagon that meets the marked boundary at two
distinct corners meets it at consecutive positions of both faces. -/
theorem boundary_contact (h : ThreeConnected M.graph) (hn : 0 < n) {f : Fin p}
    {i j : Fin 5} {a b : Fin n} (hij : i ≠ j)
    (ha : M.tail (Sum.inr (f, i)) = M.tail (Sum.inl a))
    (hb : M.tail (Sum.inr (f, j)) = M.tail (Sum.inl b)) :
    (faceNext n p (Sum.inr (f, i)) = Sum.inr (f, j) ∨
        faceNext n p (Sum.inr (f, j)) = Sum.inr (f, i)) ∧
      (faceNext n p (Sum.inl a) = Sum.inl b ∨ faceNext n p (Sum.inl b) = Sum.inl a) := by
  have hab : a ≠ b := by
    rintro rfl
    exact hij (M.pentagons_simple f (ha.trans hb.symm))
  have e1 : dartFace (Sum.inr (f, i) : Dart n p) = dartFace (Sum.inr (f, j) : Dart n p) := rfl
  have e2 : dartFace (Sum.inl a : Dart n p) = dartFace (Sum.inl b : Dart n p) := rfl
  refine ⟨M.consecutive_of_shared h hn e1 e2 (by simp [dartFace]) ?_ ha hb,
    M.consecutive_of_shared h hn e2 e1 (by simp [dartFace]) ?_ ha.symm hb.symm⟩
  · intro e
    exact hij (by simpa using e)
  · intro e
    exact hab (by simpa using e)

end SphereMap

end Pentagulation
