import SixCell.SixCellBasis

/-!
# Sharp separation of the regular 600-cell

An application of the final Newton basis element, which has sign opposite
to the error factor on [-2,φ]. The strictly positive degree-one coefficient
forces the centroid to vanish at equality. This also rules out a 121st point.
-/
noncomputable section
namespace SixCell
open Finset

lemma basis14_sign (t : ℝ) (ht : -2 ≤ t) (hu : t ≤ gold) : basis14 t ≤ 0 := by
  have h : t^2-t-1 = (t-(1-gold)) * (t-gold) := by linarith [golden]
  have eq : basis14 t =
      (t+2) * (t^2+t-1)^2 * (t+1)^2 * (t-(1-gold))^2 * t^2 * (t-1)^2 * (t-gold) := by
    unfold basis14
    rw [h]
    ring
  rw [eq]
  have : 0 ≤ t+2 := by linarith
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hu)

lemma basis14_zero : total vertices basis14 = 0 := by
  rw [total_vertices]
  have h : (-gold)^2 + -gold - 1 = 0 := by linarith [golden]
  have i : (gold-1)^2 + (gold-1) - 1 = 0 := by linarith [golden]
  have j : (1-gold)^2 - (1-gold) - 1 = 0 := by linarith [golden]
  have k : gold^2 - gold - 1 = 0 := by linarith [golden]
  simp only [shellSum, basis14, h, i, j, k]
  ring

lemma centroid (x : Cloud) (hx : OnSphere x)
    (hs : ∀ i j, i ≠ j → 2 * inner ℝ (x i) (x j) ≤ gold) :
    ∑ i, x i = 0 := by
  have neg : total x basis14 ≤ 0 := by
    apply sum_nonpos
    intro q hq
    exact basis14_sign _ (arg_mem hx hq).1
      (hs _ _ (Ne.symm (off_ne (q := q) pairs_eq hq)))
  have e := last_bound x hx
  have v : total vertices (zonal 1) = -240 := by
    rw [total_vertices]
    simp only [shellSum, poly1]
    ring
  have ee : total x (zonal 1) ≤ -240 := by
    have sub (y : Cloud) : total y (fun t => basis14 t - zonal 1 t) =
        total y basis14 - total y (zonal 1) := by simp only [total, sum_sub_distrib]
    rw [gap, sub, sub, v, basis14_zero] at e
    linarith
  have a := total_all hx (zonal 1)
  simp only [zonal, ← mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq] at a
  simp only [zonal] at ee
  apply norm_eq_zero.mp
  nlinarith

theorem separated_card {n : ℕ} (x : Fin n → V) (hx : ∀ i, ‖x i‖ = 1)
    (hs : ∀ i j, i ≠ j → 2 * inner ℝ (x i) (x j) ≤ gold) : n ≤ 120 := by
  have inj : Function.Injective x := by
    intro i j e
    by_contra h
    have k := hs i j h
    rw [e, real_inner_self_eq_norm_sq, hx] at k
    linarith [gold_bounds.2]
  by_contra! h
  let y : Fin 121 → V := fun i => x (Fin.castLE h i)
  have cen (f : Fin 120 → Fin 121) (hf : Function.Injective f) :
      ∑ i, y (f i) = 0 := by
    have g : Function.Injective (fun i => Fin.castLE h (f i)) :=
      (Fin.castLE_injective h).comp hf
    exact centroid (y ∘ f) ⟨inj.comp g, fun _ => hx _⟩ (fun i j hij => hs _ _ (g.ne hij))
  have e : y 0 = y (Fin.last 120) := by
    calc
      _ = ∑ i, y i := by rw [Fin.sum_univ_succ, cen Fin.succ (Fin.succ_injective 120), add_zero]
      _ = _ := by rw [Fin.sum_univ_castSucc, cen Fin.castSucc (Fin.castSucc_injective 120), zero_add]
  have ne : (0 : Fin 121) ≠ Fin.last 120 := by decide
  exact ne ((Fin.castLE_injective h) (inj e))

theorem vertices_separated (i j : Fin 120) (hij : i ≠ j) :
    2 * inner ℝ (vertices i) (vertices j) ≤ gold := by
  let f := fun t : ℝ => max 0 (t-gold)
  have h : total vertices f = 0 := by
    rw [total_vertices, shellSum]
    obtain ⟨l,u⟩ := gold_bounds
    simp only [f]
    have z (t : ℝ) (ht : t ≤ gold) : max 0 (t-gold) = 0 := max_eq_left (by linarith)
    rw [z (-2) (by linarith), z 0 (by linarith), z 1 (by linarith), z (-1) (by linarith),
      z gold le_rfl, z (-gold) (by linarith), z (gold-1) (by linarith), z (1-gold) (by linarith)]
    ring
  have hq : (i,j) ∈ pairs := by
    have mem {ι : Type} [Fintype ι] [DecidableEq ι] {s : Finset (ι × ι)}
        (hs : s = off ι) {a b : ι} (h : a ≠ b) : (a,b) ∈ s := by
      subst s
      exact mem_filter.mpr ⟨mem_univ _, Ne.symm h⟩
    exact mem pairs_eq hij
  have h0 := (sum_eq_zero_iff_of_nonneg (s := pairs) (f := fun q => f (arg vertices q))
    (fun _ _ => le_max_left _ _)).mp h (i,j) hq
  exact sub_nonpos.mp (le_trans (le_max_right _ _) h0.le)

/-- Largest size of a spherical code in dimension four with minimum angle
at least 36 degrees. The witness consists of the actual 600-cell vertices. -/
theorem max_code :
    IsGreatest {n : ℕ | ∃ x : Fin n → V, (∀ i, ‖x i‖ = 1) ∧
      ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ Real.cos (Real.pi / 5)} 120 := by
  rw [Real.cos_pi_div_five]
  constructor
  · refine ⟨vertices, vertices_onSphere.2, fun i j h => ?_⟩
    have e := vertices_separated i j h
    unfold gold at e
    linarith
  · rintro n ⟨x,hx,hs⟩
    apply separated_card x hx
    intro i j h
    unfold gold
    linarith [hs i j h]

#print axioms max_code

end SixCell
