import Pentagulation.PentagulationLowerBridge

/-!
# The chain complex of a combinatorial disk over `ZMod 2`

For the planar edge bound (`Pentagulation/PentagulationLowerPeelingPlanarStatement.lean`) we use the
cellular chain complex of a disk with coefficients in `ZMod 2`, written on darts:

* the edge space of a reverse-closed dart set `H` is the space of functions on darts that
  agree on a dart and its reverse and vanish off `H`; twice its dimension is `|H|`;
* the boundary `bd y v` sums `y` over the darts leaving `v`;
* the coboundary `cob x d` of a function on faces (the outer face included) is
  `x (face d) + x (face (reverse d))`.

The facts proved here: `bd ∘ cob = 0` (each vertex sees every face change an even number of
times as one turns around it), the kernel of `cob` is the constants (the faces are joined
across darts, by connectedness and the vertex orbits), and every function on vertices with
sum zero is a boundary of the edge space of the whole disk (connectedness).
-/

namespace Pentagulation.LowerBridge.PlanarBound

open Module Finset

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F] (K : Disk V D F)

theorem zmod_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

theorem zmod_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

theorem zmod_eq_one_of_ne_zero (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  revert a; decide

theorem zmod_add_rearrange (a b c : ZMod 2) : c + b = (a + b) + (a + c) := by
  revert a b c; decide

theorem zmod_ite_add_ite_ne_zero (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0 : ZMod 2) + (if q then 1 else 0) ≠ 0) ↔ ¬ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, show (1 + 1 : ZMod 2) = 0 by decide]

/-- A sum in `ZMod 2` is the parity of the number of nonzero terms. -/
theorem zmod_sum_eq_card {ι : Type} (s : Finset ι) (y : ι → ZMod 2) :
    ∑ i ∈ s, y i = ((s.filter fun i => y i ≠ 0).card : ZMod 2) := by
  rw [← Finset.sum_filter_ne_zero, Finset.sum_congr rfl
    (fun i hi => zmod_eq_one_of_ne_zero _ (Finset.mem_filter.mp hi).2)]
  simp

/-! ## The edge space -/

/-- Symmetric dart functions vanishing off `H`: the edge space of `H` over `ZMod 2`. -/
def edgeSpace (H : Finset D) : Submodule (ZMod 2) (D → ZMod 2) where
  carrier := {y | ∀ d, y (K.reverse d) = y d ∧ (d ∉ H → y d = 0)}
  add_mem' {y z} hy hz d := by
    refine ⟨?_, fun h => ?_⟩
    · simp [(hy d).1, (hz d).1]
    · simp [(hy d).2 h, (hz d).2 h]
  zero_mem' d := by simp
  smul_mem' c y hy d := by
    refine ⟨?_, fun h => ?_⟩
    · simp [(hy d).1]
    · simp [(hy d).2 h]

theorem mem_edgeSpace {H : Finset D} {y : D → ZMod 2} :
    y ∈ edgeSpace K H ↔ ∀ d, y (K.reverse d) = y d ∧ (d ∉ H → y d = 0) := Iff.rfl

theorem edgeSpace_mono {H H' : Finset D} (h : H ⊆ H') : edgeSpace K H ≤ edgeSpace K H' :=
  fun _ hy d => ⟨(hy d).1, fun hd => (hy d).2 (fun hd' => hd (h hd'))⟩

/-- A choice of one dart from each edge. -/
def IsReps (R : Finset D) : Prop := ∀ d, K.reverse d ∈ R ↔ d ∉ R

theorem exists_reps : ∃ R, IsReps K R := by
  classical
  let idx := Fintype.equivFin D
  refine ⟨univ.filter fun d => idx d < idx (K.reverse d), fun d => ?_⟩
  have hne : idx (K.reverse d) ≠ idx d :=
    fun h => K.endpoints_ne d (congrArg K.tail (idx.injective h).symm)
  simp only [mem_filter, mem_univ, true_and, K.reverse_involutive d, not_lt]
  exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h hne⟩

theorem two_mul_card_inter [DecidableEq D] {R : Finset D} (hR : IsReps K R) {H : Finset D}
    (hH : ∀ d ∈ H, K.reverse d ∈ H) : 2 * (H ∩ R).card = H.card := by
  have h1 := Finset.card_inter_add_card_sdiff H R
  have h2 : (H \ R).card = (H ∩ R).card := by
    refine Finset.card_nbij' K.reverse K.reverse ?_ ?_ ?_ ?_
    · intro d hd
      simp only [coe_sdiff, coe_inter, Set.mem_sdiff, Set.mem_inter_iff, mem_coe] at hd ⊢
      exact ⟨hH d hd.1, (hR d).mpr hd.2⟩
    · intro d hd
      simp only [coe_sdiff, coe_inter, Set.mem_sdiff, Set.mem_inter_iff, mem_coe] at hd ⊢
      exact ⟨hH d hd.1, fun h => ((hR d).mp h) hd.2⟩
    · intro d _; exact K.reverse_involutive d
    · intro d _; exact K.reverse_involutive d
  omega

/-- The indicator of the edge of `d`. -/
def edgeVec [DecidableEq D] (d : D) : D → ZMod 2 := Pi.single d 1 + Pi.single (K.reverse d) 1

theorem edgeVec_apply [DecidableEq D] (d e : D) :
    edgeVec K d e = (if e = d then 1 else 0) + (if e = K.reverse d then 1 else 0) := by
  simp [edgeVec, Pi.single_apply]

theorem edgeVec_mem [DecidableEq D] {H : Finset D} (hH : ∀ d ∈ H, K.reverse d ∈ H) {d : D}
    (hd : d ∈ H) :
    edgeVec K d ∈ edgeSpace K H := by
  intro e
  refine ⟨?_, fun he => ?_⟩
  · have h1 : K.reverse e = d ↔ e = K.reverse d :=
      ⟨fun h => by rw [← h, K.reverse_involutive], fun h => by rw [h, K.reverse_involutive]⟩
    have h2 : K.reverse e = K.reverse d ↔ e = d := K.reverse.injective.eq_iff
    rw [edgeVec_apply, edgeVec_apply, if_congr h1 rfl rfl, if_congr h2 rfl rfl, add_comm]
  · have h1 : e ≠ d := fun h => he (h ▸ hd)
    have h2 : e ≠ K.reverse d := fun h => he (h ▸ hH d hd)
    simp [edgeVec_apply, h1, h2]

/-- Extension from chosen darts to the edge space. -/
def extend [DecidableEq D] (A : Finset D) : (A → ZMod 2) →ₗ[ZMod 2] (D → ZMod 2) where
  toFun z := ∑ a : A, z a • edgeVec K a
  map_add' z w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

theorem extend_apply [DecidableEq D] {R : Finset D} (hR : IsReps K R) {A : Finset D} (hA : A ⊆ R)
    (z : A → ZMod 2) (a : A) : extend K A z a = z a := by
  show (∑ b : A, z b • edgeVec K b) (a : D) = z a
  rw [Finset.sum_apply, Finset.sum_eq_single a]
  · have : (a : D) ≠ K.reverse a := fun h => K.endpoints_ne a (congrArg K.tail h)
    simp [edgeVec_apply, this]
  · intro b _ hb
    have h1 : (a : D) ≠ b := fun h => hb (Subtype.ext h.symm)
    have h2 : (a : D) ≠ K.reverse b := fun h => ((hR b).mp (h ▸ hA a.2)) (hA b.2)
    simp [edgeVec_apply, h1, h2]
  · simp

/-- Two members of the edge space agreeing on the chosen darts of `H` agree. -/
theorem eq_of_eq_on_reps [DecidableEq D] {R : Finset D} (hR : IsReps K R) {H : Finset D}
    {y w : D → ZMod 2} (hy : y ∈ edgeSpace K H)
    (hw : w ∈ edgeSpace K H) (h : ∀ a ∈ H ∩ R, y a = w a) : y = w := by
  have hR' (d : D) (hd : d ∈ R) : y d = w d := by
    by_cases hdH : d ∈ H
    · exact h d (mem_inter.mpr ⟨hdH, hd⟩)
    · rw [(hy d).2 hdH, (hw d).2 hdH]
  funext d
  by_cases hd : d ∈ R
  · exact hR' d hd
  · rw [← (hy d).1, ← (hw d).1]
    exact hR' _ ((hR d).mpr hd)

/-- Twice the dimension of the edge space of a reverse-closed dart set is its size. -/
theorem finrank_edgeSpace [DecidableEq D] {R : Finset D} (hR : IsReps K R) {H : Finset D}
    (hH : ∀ d ∈ H, K.reverse d ∈ H) : 2 * finrank (ZMod 2) (edgeSpace K H) = H.card := by
  rw [← two_mul_card_inter K hR hH]
  congr 1
  apply le_antisymm
  · let res : edgeSpace K H →ₗ[ZMod 2] ((H ∩ R : Finset D) → ZMod 2) :=
      { toFun := fun y a => y.1 a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective res := by
      intro y w hyw
      exact Subtype.ext (eq_of_eq_on_reps K hR y.2 w.2
        (fun a ha => congrFun hyw ⟨a, ha⟩))
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  · have hinj : Function.Injective (extend K (H ∩ R)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      funext a
      have := congrFun hz a
      rwa [extend_apply K hR inter_subset_right] at this
    have hle : LinearMap.range (extend K (H ∩ R)) ≤ edgeSpace K H := by
      rintro _ ⟨z, rfl⟩
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (edgeVec_mem K hH (mem_inter.mp a.2).1)
    calc (H ∩ R).card = finrank (ZMod 2) (LinearMap.range (extend K (H ∩ R))) := by
          rw [LinearMap.finrank_range_of_inj hinj, finrank_fintype_fun_eq_card,
            Fintype.card_coe]
      _ ≤ _ := Submodule.finrank_mono hle

/-! ## Boundary and coboundary -/

/-- The boundary: `bd y v` is the sum of `y` over the darts leaving `v`. -/
def bd [DecidableEq V] : (D → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun y v := ∑ d ∈ univ.filter (fun d => K.tail d = v), y d
  map_add' y w := by funext v; simp [Finset.sum_add_distrib]
  map_smul' c y := by funext v; simp [Finset.mul_sum]

theorem bd_apply [DecidableEq V] (y : D → ZMod 2) (v : V) :
    bd K y v = ∑ d ∈ univ.filter (fun d => K.tail d = v), y d := rfl

/-- The coboundary of a function on faces, the outer face `none` included. -/
def cob : (Option F → ZMod 2) →ₗ[ZMod 2] (D → ZMod 2) where
  toFun x d := x (K.face d) + x (K.face (K.reverse d))
  map_add' x w := by funext d; simp only [Pi.add_apply]; ring
  map_smul' c x := by funext d; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem cob_apply (x : Option F → ZMod 2) (d : D) :
    cob K x d = x (K.face d) + x (K.face (K.reverse d)) := rfl

theorem cob_mem (x : Option F → ZMod 2) : cob K x ∈ edgeSpace K univ :=
  fun d => ⟨by rw [cob_apply, cob_apply, K.reverse_involutive d, add_comm],
    fun h => absurd (mem_univ d) h⟩

/-- Turning around a vertex, each face is entered as often as it is left. -/
theorem bd_cob [DecidableEq V] (x : Option F → ZMod 2) : bd K (cob K x) = 0 := by
  funext v
  simp only [bd_apply, cob_apply, Finset.sum_add_distrib, Pi.zero_apply]
  have h : ∑ d ∈ univ.filter (fun d => K.tail d = v), x (K.face (K.reverse d)) =
      ∑ d ∈ univ.filter (fun d => K.tail d = v), x (K.face d) := by
    refine Finset.sum_nbij' (fun d => K.next (K.reverse d))
      (fun d => K.reverse (K.next.symm d)) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd ⊢
      rw [K.facial_step, K.reverse_involutive]; exact hd
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd ⊢
      rw [← K.facial_step, Equiv.apply_symm_apply]; exact hd
    · intro d _
      simp [K.reverse_involutive d]
    · intro d _
      simp [K.reverse_involutive (K.next.symm d)]
    · intro d _
      simp [K.face_next]
  rw [h, zmod_add_self]

/-- Every face, the outer one included, has a dart. -/
theorem exists_face_eq (f : Option F) : ∃ d, K.face d = f := by
  cases f with
  | none => exact K.outer_nonempty
  | some f => exact K.face_surjective f

/-- The faces are joined across darts: a function on faces with zero coboundary is constant. -/
theorem eq_of_cob_eq_zero {x : Option F → ZMod 2} (hx : cob K x = 0) (f g : Option F) :
    x f = x g := by
  have hc (d : D) : x (K.face (K.reverse d)) = x (K.face d) := by
    have := congrFun hx d
    rw [cob_apply, Pi.zero_apply, zmod_add_eq_zero_iff] at this
    exact this.symm
  have hσ (d : D) : x (K.face (K.next (K.reverse d))) = x (K.face d) := by
    rw [K.face_next, hc]
  have hiter (k : ℕ) (d : D) : x (K.face (((K.next ∘ K.reverse)^[k]) d)) = x (K.face d) := by
    induction k generalizing d with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.comp_apply, hσ, ih]
  have hvert (d e : D) (h : K.tail d = K.tail e) : x (K.face d) = x (K.face e) := by
    obtain ⟨k, hk⟩ := K.vertex_orbit d e h
    rw [← hk, hiter]
  have hall (d e : D) : x (K.face d) = x (K.face e) := by
    suffices ∀ w, Relation.ReflTransGen
        (fun a b => ∃ d, K.tail d = a ∧ K.tail (K.reverse d) = b) (K.tail d) w →
        ∀ e, K.tail e = w → x (K.face d) = x (K.face e) from
      this _ (K.connected _ _) e rfl
    intro w hw
    induction hw with
    | refl => intro e he; exact hvert d e he.symm
    | tail _ hstep ih =>
      obtain ⟨d', hd', hd''⟩ := hstep
      intro e he
      rw [ih d' hd', ← hc d', hvert _ _ (hd''.trans he.symm)]
  obtain ⟨df, rfl⟩ := exists_face_eq K f
  obtain ⟨dg, rfl⟩ := exists_face_eq K g
  exact hall df dg

/-! ## Boundaries of the whole disk -/

/-- The sum of the coordinates. -/
def sumL (ι : Type) [Fintype ι] : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun w := ∑ i, w i
  map_add' w z := by simp [Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.mul_sum]

theorem sumL_apply {ι : Type} [Fintype ι] (w : ι → ZMod 2) : sumL ι w = ∑ i, w i := rfl

theorem finrank_ker_sumL (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    finrank (ZMod 2) (LinearMap.ker (sumL ι)) + 1 = Fintype.card ι := by
  have hsurj : Function.Surjective (sumL ι) := by
    intro c
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨Pi.single i c, by simp [sumL_apply]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (sumL ι)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    finrank_fintype_fun_eq_card] at h
  omega

theorem bd_edgeVec [DecidableEq V] [DecidableEq D] (d : D) :
    bd K (edgeVec K d) = Pi.single (K.tail d) 1 + Pi.single (K.tail (K.reverse d)) 1 := by
  funext v
  simp only [bd_apply, edgeVec_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
    mem_filter, mem_univ, true_and, Pi.add_apply, Pi.single_apply]
  simp only [eq_comm]

/-- Every function on vertices with sum zero is the boundary of a member of the edge space. -/
theorem ker_sumL_le [DecidableEq V] [DecidableEq D] :
    LinearMap.ker (sumL V) ≤ (edgeSpace K univ).map (bd K) := by
  let M := (edgeSpace K univ).map (bd K)
  have hedge (d : D) : Pi.single (K.tail d) 1 + Pi.single (K.tail (K.reverse d)) 1 ∈ M := by
    rw [← bd_edgeVec]
    exact Submodule.mem_map_of_mem (edgeVec_mem K (fun d _ => mem_univ _) (mem_univ d))
  obtain ⟨d₀, -⟩ := K.outer_nonempty
  set v₀ := K.tail d₀
  have hpair (u : V) : (Pi.single u 1 + Pi.single v₀ 1 : V → ZMod 2) ∈ M := by
    induction K.connected v₀ u with
    | refl =>
      have : (Pi.single v₀ 1 + Pi.single v₀ 1 : V → ZMod 2) = 0 := by
        funext v; simp only [Pi.add_apply, Pi.zero_apply, zmod_add_self]
      rw [this]; exact M.zero_mem
    | tail _ hstep ih =>
      obtain ⟨d, hd1, hd2⟩ := hstep
      have h := M.add_mem ih (hedge d)
      rw [hd1, hd2] at h
      convert h using 1
      funext v
      simp only [Pi.add_apply]
      exact zmod_add_rearrange _ _ _
  intro w hw
  rw [LinearMap.mem_ker, sumL_apply] at hw
  have hw' : w = ∑ u, w u • (Pi.single u 1 + Pi.single v₀ 1 : V → ZMod 2) := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hw, zero_mul, add_zero]
    simp [Pi.single_apply]
  rw [hw']
  exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (hpair u)

/-- The boundary of a member of an edge space has coordinate sum zero. -/
theorem sum_bd [DecidableEq V] {H : Finset D} {y : D → ZMod 2} (hy : y ∈ edgeSpace K H) :
    ∑ v, bd K y v = 0 := by
  simp only [bd_apply]
  rw [Finset.sum_fiberwise]
  refine Finset.sum_involution (fun d _ => K.reverse d) ?_ ?_ (fun d _ => mem_univ _) ?_
  · intro d _; rw [(hy d).1, zmod_add_self]
  · intro d _ _ h; exact K.endpoints_ne d (congrArg K.tail h).symm
  · intro d _; exact K.reverse_involutive d

end Pentagulation.LowerBridge.PlanarBound
