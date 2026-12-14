import Pentagulation.PentagulationLowerDisk
import Pentagulation.PentagulationFacial

/-!
# The radial complex of a rotation system

The radial-complex argument of `PentagulationFacial` (commit 240d9c7) applies before a
distinguished outer face is chosen. Its two rank bounds give the spherical
Euler inequality and the separation potential when equality holds.
-/

namespace Pentagulation.LowerBridge

/-- The rotation-system data used for radial rank calculations. The face type
includes the outer face. -/
structure RotationData (V D F : Type) where
  tail : D → V
  reverse : Equiv.Perm D
  reverse_involutive : Function.Involutive reverse
  reverse_ne : ∀ d, reverse d ≠ d
  next : Equiv.Perm D
  tail_faceNext : ∀ d, tail (next d) = tail (reverse d)
  tail_surjective : Function.Surjective tail
  vertex_orbit : ∀ d e, tail d = tail e → ∃ k : ℕ, ((next ∘ reverse)^[k]) d = e
  face : D → F
  face_next : ∀ d, face (next d) = face d
  face_surjective : Function.Surjective face
  nonemptyFaces : Nonempty F
  connected : ∀ u w, Relation.ReflTransGen (fun x y => ∃ d, tail d = x ∧ tail (reverse d) = y) u w

def Disk.rotationData {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
    (K : Disk V D F) : RotationData V D (Option F) where
  tail := K.tail
  reverse := K.reverse
  reverse_involutive := K.reverse_involutive
  reverse_ne d e := K.endpoints_ne d (congrArg K.tail e.symm)
  next := K.next
  tail_faceNext := K.facial_step
  tail_surjective := K.tail_surjective
  vertex_orbit := K.vertex_orbit
  face := K.face
  face_next := K.face_next
  face_surjective := by
    rintro (_ | f)
    · exact K.outer_nonempty
    · exact K.face_surjective f
  nonemptyFaces := ⟨none⟩
  connected := K.connected

namespace RotationData

open Matrix Module
open SphereMap

variable {V D F : Type} (M : RotationData V D F)

theorem reverse_reverse (d : D) : M.reverse (M.reverse d) = d := M.reverse_involutive d

theorem const_of_dart {α : Type*} (g : V → α)
    (hg : ∀ d, g (M.tail (M.reverse d)) = g (M.tail d)) (a b : V) : g a = g b := by
  induction M.connected a b with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨d, hd, hd'⟩ := h
    exact ih.trans (by rw [← hd, ← hd', hg])

theorem eq_of_rot_invariant {α : Type*} (y : D → α)
    (hy : ∀ d, y (M.next (M.reverse d)) = y d) {d e : D}
    (h : M.tail d = M.tail e) : y d = y e := by
  obtain ⟨k, hk⟩ := M.vertex_orbit d e h
  rw [← hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [Function.comp_apply, hy]

/-- The adjacency relation on face labels, allowing loops at bridges. -/
def FaceAdj (f g : F) : Prop :=
  ∃ d, M.face d = f ∧ M.face (M.reverse d) = g

theorem faceAdj_symm {f g : F} (h : M.FaceAdj f g) : M.FaceAdj g f := by
  obtain ⟨d, h, h'⟩ := h
  exact ⟨M.reverse d, h', (congrArg M.face (M.reverse_involutive d)).trans h⟩

theorem face_connected (f g : F) : Relation.ReflTransGen M.FaceAdj f g := by
  have localReach (d e : D) (h : M.tail d = M.tail e) :
      Relation.ReflTransGen M.FaceAdj (M.face d) (M.face e) := by
    obtain ⟨k, hk⟩ := M.vertex_orbit d e h
    rw [← hk]
    clear hk
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.comp_apply, M.face_next]
      exact ih.tail ⟨_, rfl, rfl⟩
  let rep (v : V) := Function.surjInv M.tail_surjective v
  have hrep (v : V) : M.tail (rep v) = v := Function.surjInv_eq M.tail_surjective v
  have across {v w : V} (h : ∃ d, M.tail d = v ∧ M.tail (M.reverse d) = w) :
      Relation.ReflTransGen M.FaceAdj (M.face (rep v)) (M.face (rep w)) := by
    obtain ⟨d, hd, hh⟩ := h
    refine (localReach (rep v) d ((hrep v).trans hd.symm)).trans ?_
    rw [← M.face_next d]
    exact localReach (M.next d) (rep w) (((M.tail_faceNext d).trans hh).trans (hrep w).symm)
  obtain ⟨d, rfl⟩ := M.face_surjective f
  obtain ⟨e, rfl⟩ := M.face_surjective g
  have h : Relation.ReflTransGen M.FaceAdj (M.face (rep (M.tail d))) (M.face (rep (M.tail e))) :=
    Relation.ReflTransGen.lift' (M.face ∘ rep) (fun _ _ h => across h) _ _ (M.connected _ _)
  exact (localReach d _ (hrep _).symm).trans (h.trans (localReach _ e (hrep _)))

/-- The difference of a dart function from its facial predecessor. -/
def shiftMap : (D → ZMod 2) →ₗ[ZMod 2] (D → ZMod 2) where
  toFun y d := y d + y (M.next.symm d)
  map_add' x y := by ext d; simp only [Pi.add_apply]; ring
  map_smul' c x := by ext d; simp only [Pi.smul_apply, RingHom.id_apply]; ring

variable [Fintype V] [Fintype D] [Fintype F] [DecidableEq V] [DecidableEq F]

/-- Corner–node incidence: a dart is incident with its tail and its face. -/
def incidence : Matrix (V ⊕ F) (D) (ZMod 2) :=
  fun x d => match x with
    | Sum.inl u => if M.tail d = u then 1 else 0
    | Sum.inr f => if M.face d = f then 1 else 0

/-- The edge-doubling map `x ↦ x + x ∘ reverse`. -/
def edgeMap : (D → ZMod 2) →ₗ[ZMod 2] (D → ZMod 2) where
  toFun x d := x d + x (M.reverse d)
  map_add' x y := by ext d; simp only [Pi.add_apply]; ring
  map_smul' c x := by ext d; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring



omit [Fintype V] [Fintype F] in
theorem incidence_mulVec_inl (z : D → ZMod 2) (u : V) :
    (M.incidence *ᵥ z) (Sum.inl u) = ∑ d, if M.tail d = u then z d else 0 := by
  simp only [Matrix.mulVec, dotProduct, incidence]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

omit [Fintype V] [Fintype F] in
theorem incidence_mulVec_inr (z : D → ZMod 2) (f : F) :
    (M.incidence *ᵥ z) (Sum.inr f) = ∑ d, if M.face d = f then z d else 0 := by
  simp only [Matrix.mulVec, dotProduct, incidence]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

omit [Fintype V] [Fintype F] in
/-- Edge cells are cycles of the radial complex. -/
theorem incidence_shift_edge (x : D → ZMod 2) :
    M.incidence *ᵥ (M.shiftMap (M.edgeMap x)) = 0 := by
  set y := M.edgeMap x with hy
  have hrev : ∀ d, y (M.reverse d) = y d := by
    intro d
    simp only [hy, edgeMap, LinearMap.coe_mk, AddHom.coe_mk, M.reverse_reverse]
    ring
  funext node
  rcases node with u | f
  · rw [incidence_mulVec_inl]
    simp only [shiftMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have h1 : (∑ c, if M.tail c = u then y ((M.next).symm c) else 0) =
        ∑ c, if M.tail c = u then y c else 0 := by
      rw [← Equiv.sum_comp (M.next)]
      simp only [Equiv.symm_apply_apply, M.tail_faceNext]
      rw [← Equiv.sum_comp M.reverse]
      simp only [M.reverse_reverse, hrev]
    have h2 : (∑ c, if M.tail c = u then y c + y ((M.next).symm c) else 0) =
        (∑ c, if M.tail c = u then y c else 0) +
          ∑ c, if M.tail c = u then y ((M.next).symm c) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp
    rw [h2, h1, two_eq_zero]
  · rw [incidence_mulVec_inr]
    simp only [shiftMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have h1 : (∑ c, if M.face c = f then y ((M.next).symm c) else 0) =
        ∑ c, if M.face c = f then y c else 0 := by
      rw [← Equiv.sum_comp (M.next)]
      simp only [Equiv.symm_apply_apply, M.face_next]
    have h2 : (∑ c, if M.face c = f then y c + y ((M.next).symm c) else 0) =
        (∑ c, if M.face c = f then y c else 0) +
          ∑ c, if M.face c = f then y ((M.next).symm c) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp
    rw [h2, h1, two_eq_zero]

/-- Corner cycles: the kernel of the incidence map. -/
abbrev cycles : Submodule (ZMod 2) (D → ZMod 2) :=
  LinearMap.ker M.incidence.mulVecLin

/-- Boundaries of edge cells. -/
abbrev cellBoundaries : Submodule (ZMod 2) (D → ZMod 2) :=
  LinearMap.range (M.shiftMap ∘ₗ M.edgeMap)

omit [Fintype V] [Fintype F] in
theorem cellBoundaries_le : M.cellBoundaries ≤ M.cycles := by
  rintro _ ⟨x, rfl⟩
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, LinearMap.coe_comp,
    Function.comp_apply]
  exact M.incidence_shift_edge x


omit [Fintype D] in
/-- The transposed incidence map has only constant kernel. -/
theorem ker_transpose_le :
    LinearMap.ker M.incidence.transpose.mulVecLin ≤ constants (V ⊕ F) := by
  intro y hy
  have hval : ∀ d, y (Sum.inl (M.tail d)) = y (Sum.inr (M.face d)) := by
    intro d
    have h0 := congrFun (show M.incidence.transpose *ᵥ y = 0 from hy) d
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      incidence, Pi.zero_apply] at h0
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at h0
    have := two_eq_zero (y (Sum.inr (M.face d)))
    calc y (Sum.inl (M.tail d)) = y (Sum.inl (M.tail d)) + 0 := by ring
      _ = y (Sum.inl (M.tail d)) + (y (Sum.inr (M.face d)) + y (Sum.inr (M.face d))) := by
        rw [this]
      _ = (y (Sum.inl (M.tail d)) + y (Sum.inr (M.face d))) + y (Sum.inr (M.face d)) := by
        ring
      _ = y (Sum.inr (M.face d)) := by rw [h0]; ring
  have hconst : ∀ a b : V, y (Sum.inl a) = y (Sum.inl b) := by
    apply M.const_of_dart (fun u => y (Sum.inl u))
    intro d
    rw [← M.tail_faceNext, hval, hval, M.face_next]
  obtain ⟨f₀⟩ := M.nonemptyFaces
  obtain ⟨d₀, -⟩ := M.face_surjective f₀
  apply mem_constants y (Sum.inl (M.tail d₀))
  rintro (u | f)
  · exact hconst u _
  · obtain ⟨d, rfl⟩ := M.face_surjective f
    rw [← hval]
    exact hconst _ _

/-- Kernel bound for the corner cycles. -/
theorem finrank_cycles_le :
    finrank (ZMod 2) M.cycles + (Fintype.card V + Fintype.card F) ≤ Fintype.card D + 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker M.incidence.mulVecLin
  have hrnT := LinearMap.finrank_range_add_finrank_ker M.incidence.transpose.mulVecLin
  have hrank : finrank (ZMod 2) (LinearMap.range M.incidence.transpose.mulVecLin) =
      finrank (ZMod 2) (LinearMap.range M.incidence.mulVecLin) := by
    have := Matrix.rank_transpose M.incidence
    simpa [Matrix.rank] using this
  have hkerT : finrank (ZMod 2) (LinearMap.ker M.incidence.transpose.mulVecLin) ≤ 1 :=
    (Submodule.finrank_mono (M.ker_transpose_le)).trans (finrank_constants_le _)
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  rw [Module.finrank_fintype_fun_eq_card] at hrnT
  simp only [Fintype.card_sum] at hrnT
  show finrank (ZMod 2) (LinearMap.ker M.incidence.mulVecLin) + _ ≤ _
  omega

omit [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F] in
/-- The doubled edge functions have at least half the dimension. -/
theorem finrank_edgeMap_range :
    Fintype.card D ≤ 2 * finrank (ZMod 2) (LinearMap.range M.edgeMap) := by
  classical
  have hrn := LinearMap.finrank_range_add_finrank_ker M.edgeMap
  rw [Module.finrank_fintype_fun_eq_card] at hrn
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
    let o := Fintype.equivFin (D)
    refine ⟨fun d => if o d < o (M.reverse d) then y d else 0, ?_⟩
    funext d
    simp only [edgeMap, LinearMap.coe_mk, AddHom.coe_mk, M.reverse_reverse]
    have hne : o d ≠ o (M.reverse d) := fun he => M.reverse_ne d (o.injective he).symm
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le), add_zero]
    · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt, zero_add, hy']
  have := Submodule.finrank_mono hle
  omega

omit [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F] in
/-- Shift-invariant doubled edge functions are constant. -/
theorem shift_ker_le :
    (LinearMap.ker ((M.shiftMap).domRestrict (LinearMap.range M.edgeMap))).map
      (LinearMap.range M.edgeMap).subtype ≤ constants (D) := by
  rintro z ⟨⟨y, hyr⟩, hy, rfl⟩
  have hy : (M.shiftMap) y = 0 := LinearMap.mem_ker.mp hy
  obtain ⟨x, rfl⟩ := hyr
  show M.edgeMap x ∈ _
  set w := M.edgeMap x with hw
  have hrev : ∀ d, w (M.reverse d) = w d := by
    intro d
    simp only [hw, edgeMap, LinearMap.coe_mk, AddHom.coe_mk, M.reverse_reverse]
    ring
  have hshift : ∀ c, w c = w ((M.next).symm c) := by
    intro c
    have := congrFun hy c
    simp only [shiftMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    have h2 := two_eq_zero (w ((M.next).symm c))
    calc w c = (w c + w ((M.next).symm c)) + w ((M.next).symm c) := by
          rw [add_assoc, h2, add_zero]
      _ = w ((M.next).symm c) := by rw [this, zero_add]
  have hrot : ∀ d, w (M.next (M.reverse d)) = w d := by
    intro d
    rw [hshift, Equiv.symm_apply_apply, hrev]
  -- `w` is a function of the tail, constant across darts.
  have htail : ∀ d e, M.tail d = M.tail e → w d = w e :=
    fun d e h => M.eq_of_rot_invariant w hrot h
  obtain ⟨f₀⟩ := M.nonemptyFaces
  obtain ⟨d0, -⟩ := M.face_surjective f₀
  apply mem_constants (w : D → ZMod 2) d0
  intro b
  let g : V → ZMod 2 := fun u => w (Function.surjInv M.tail_surjective u)
  have hgw : ∀ d, g (M.tail d) = w d := fun d =>
    htail _ _ (Function.surjInv_eq M.tail_surjective (M.tail d))
  have hg := M.const_of_dart g
    (fun d => by rw [hgw, hgw, hrev]) (M.tail b) (M.tail d0)
  rwa [hgw, hgw] at hg

omit [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F] in
theorem finrank_cellBoundaries :
    Fintype.card D ≤ 2 * finrank (ZMod 2) M.cellBoundaries + 2 := by
  have h1 := M.finrank_edgeMap_range
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((M.shiftMap).domRestrict (LinearMap.range M.edgeMap))
  have hrange : LinearMap.range ((M.shiftMap).domRestrict (LinearMap.range M.edgeMap)) =
      M.cellBoundaries := by
    rw [LinearMap.range_domRestrict]
    show _ = LinearMap.range ((M.shiftMap) ∘ₗ M.edgeMap)
    rw [LinearMap.range_comp]
  have hker : finrank (ZMod 2)
      (LinearMap.ker ((M.shiftMap).domRestrict (LinearMap.range M.edgeMap))) ≤ 1 := by
    rw [← Submodule.finrank_map_subtype_eq]
    exact (Submodule.finrank_mono (M.shift_ker_le)).trans (finrank_constants_le _)
  rw [hrange] at hrn
  omega

/-- Every corner cycle bounds: the radial complex has no first homology. -/
theorem cycles_eq (he : 2 * Fintype.card V + 2 * Fintype.card F = Fintype.card D + 4) :
    M.cellBoundaries = M.cycles := by
  apply Submodule.eq_of_le_of_finrank_le M.cellBoundaries_le
  have h1 := M.finrank_cycles_le
  have h2 := M.finrank_cellBoundaries
  omega

/-- A corner cycle has a side function on edges that flips exactly at its corners. -/
theorem side_function (he : 2 * Fintype.card V + 2 * Fintype.card F = Fintype.card D + 4) (z : D → ZMod 2)
    (hz : M.incidence *ᵥ z = 0) :
    ∃ y : D → ZMod 2, (∀ d, y (M.reverse d) = y d) ∧
      ∀ c, z c = y c + y ((M.next).symm c) := by
  have hmem : z ∈ M.cycles := by
    simpa [LinearMap.mem_ker] using hz
  rw [← M.cycles_eq he] at hmem
  obtain ⟨x, rfl⟩ := hmem
  refine ⟨M.edgeMap x, ?_, ?_⟩
  · intro d
    simp only [edgeMap, LinearMap.coe_mk, AddHom.coe_mk, M.reverse_reverse]
    ring
  · intro c
    rfl



include M in
/-- Euler characteristic is at most two for a connected rotation system. -/
theorem euler_le :
    2 * Fintype.card V + 2 * Fintype.card F ≤ Fintype.card D + 4 := by
  have hl := M.finrank_cellBoundaries
  have hu := M.finrank_cycles_le
  have h := Submodule.finrank_mono M.cellBoundaries_le
  omega

/-- A reversal-invariant edge function with even degree at every vertex is
the coboundary of a face function on a spherical rotation system. -/
theorem face_potential (he : 2 * Fintype.card V + 2 * Fintype.card F = Fintype.card D + 4)
    (face_orbit : ∀ d e, M.face d = M.face e → ∃ k : ℕ, (M.next^[k]) d = e)
    (w : D → ZMod 2) (hw : ∀ d, w (M.reverse d) = w d)
    (hdiv : ∀ u, (∑ d, if M.tail d = u then w d else 0) = 0) :
    ∃ side : F → ZMod 2, ∀ d, w d = side (M.face d) + side (M.face (M.reverse d)) := by
  let order := Fintype.equivFin D
  let u (d : D) : ZMod 2 := if order d < order (M.reverse d) then w d else 0
  have hu (d : D) : u d + u (M.reverse d) = w d := by
    unfold u
    rw [M.reverse_reverse, hw]
    have hne : order d ≠ order (M.reverse d) :=
      fun e => M.reverse_ne d (order.injective e.symm)
    rcases lt_or_gt_of_ne hne with h | h <;> simp [h, not_lt_of_gt h]
  have hz : M.incidence *ᵥ (M.shiftMap u) = 0 := by
    funext node
    rcases node with v | f
    · rw [M.incidence_mulVec_inl]
      change (∑ d, if M.tail d = v then u d + u (M.next.symm d) else 0) = 0
      have hshift : (∑ d, if M.tail d = v then u (M.next.symm d) else 0) =
          ∑ d, if M.tail d = v then u (M.reverse d) else 0 := by
        rw [← Equiv.sum_comp M.next]
        simp only [Equiv.symm_apply_apply, M.tail_faceNext]
        rw [← Equiv.sum_comp M.reverse (fun d => if M.tail d = v then u (M.reverse d) else 0)]
        simp only [M.reverse_reverse]
      simp_rw [ite_add_zero, Finset.sum_add_distrib, hshift]
      simp_rw [← Finset.sum_add_distrib, ← ite_add_zero, hu]
      exact hdiv v
    · rw [M.incidence_mulVec_inr]
      change (∑ d, if M.face d = f then u d + u (M.next.symm d) else 0) = 0
      have hshift : (∑ d, if M.face d = f then u (M.next.symm d) else 0) =
          ∑ d, if M.face d = f then u d else 0 := by
        rw [← Equiv.sum_comp M.next]
        simp only [Equiv.symm_apply_apply, M.face_next]
      simp_rw [ite_add_zero, Finset.sum_add_distrib, hshift, two_eq_zero]
  obtain ⟨y, hy, hshift⟩ := M.side_function he _ hz
  let pot (d : D) := u d + y d
  have step (d : D) : pot (M.next d) = pot d := by
    have h : u (M.next d) + u d = y (M.next d) + y d := by
      simpa only [shiftMap, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
        using hshift (M.next d)
    change u (M.next d) + y (M.next d) = u d + y d
    calc
      _ = (u (M.next d) + u d) + (y (M.next d) + u d) := by
        rw [add_add_add_comm, two_eq_zero, add_zero]
      _ = _ := by rw [h, add_add_add_comm, two_eq_zero, zero_add, add_comm]
  let side (f : F) := pot (Function.surjInv M.face_surjective f)
  have hs (d : D) : side (M.face d) = pot d := by
    obtain ⟨k, hk⟩ := face_orbit _ d (Function.surjInv_eq M.face_surjective _)
    unfold side
    conv_rhs => rw [← hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', step, ← ih]
  refine ⟨side, fun d => ?_⟩
  rw [hs, hs]
  show w d = (u d + y d) + (u (M.reverse d) + y (M.reverse d))
  rw [hy, add_add_add_comm, two_eq_zero, add_zero, hu]

end RotationData
end Pentagulation.LowerBridge
