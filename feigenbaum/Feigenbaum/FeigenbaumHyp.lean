import Mathlib

/-!
# A hyperbolic splitting from a contracting deflation

Abstract functional analysis for the hyperbolicity half of Lanford's theorem; nothing here is
specific to the Feigenbaum operator.

`L` is a bounded operator on a real normed space with

* an eigenvector `v`, `L v = δ • v`;
* a functional `E` with `E ∘ L = μ • E` and `E v = 0`, `μ ≠ δ`.

Choose any `u` with `E u = 1` and any functional `ψ` with `ψ v = 1`, and let
`deflOp E ψ u v x = (x - E x • u) - ψ (x - E x • u) • v` (a projection onto `ker E ∩ ker ψ`).
If the powers of the *deflated operator* `deflOp E ψ u v ∘ L` decay like `C₀ ρⁿ` with
`ρ < δ`, then (`hyperbolic_splitting`) there is an exact left eigenfunctional `φ`
(`φ ∘ L = δ • φ`, `φ v = 1`), so that `ker E = ℝ v ⊕ (ker E ∩ ker φ)` is an `L`-invariant
splitting, and `‖Lⁿ x‖ ≤ C ρⁿ ‖x‖` on `ker E ∩ ker φ` with an explicit `C`.

`pow_bound_of_conj` gives the decay of the powers from a similarity `R D S` of norm `≤ ρ`.
`gen_eigenspace_eq_span`, `eigenvalue_cases` and `complex_eigenvalue_cases` are the spectral
consequences: `δ` is algebraically simple, and every real or complex eigenvalue of `L` other
than `δ` and `μ` has modulus at most `ρ`.  (A complex eigenvalue `z` is given by the real and
imaginary parts `x`, `y` of an eigenvector: `L x = re z • x - im z • y`,
`L y = im z • x + re z • y`.)
-/

namespace Feigenbaum

/-- A positive quantity cannot both grow at rate `z` and decay at a rate `ρ < z`. -/
theorem no_decay_of_growth {a C ρ z : ℝ} (ha : 0 < a) (hρ0 : 0 ≤ ρ) (hρz : ρ < z)
    (h : ∀ n : ℕ, z ^ n * a ≤ C * ρ ^ n * a) : False := by
  have hz0 : 0 < z := lt_of_le_of_lt hρ0 hρz
  have hq0 : 0 ≤ ρ / z := by positivity
  have hq1 : ρ / z < 1 := by rw [div_lt_one hz0]; exact hρz
  have hlim : Filter.Tendsto (fun n : ℕ => C * (ρ / z) ^ n) Filter.atTop (nhds (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C
  rw [mul_zero] at hlim
  have hle : ∀ n : ℕ, 1 ≤ C * (ρ / z) ^ n := by
    intro n
    have h2 : z ^ n ≤ C * ρ ^ n := le_of_mul_le_mul_right (h n) ha
    have hzn : 0 < z ^ n := pow_pos hz0 n
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ hzn, one_mul]
    exact h2
  have := ge_of_tendsto' hlim hle
  linarith

section Splitting

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `x ↦ (x - E x • u) - ψ (x - E x • u) • v`: removes the `u` and `v` components measured by
the functionals `E` and `ψ`. -/
noncomputable def deflOp (E ψ : V →L[ℝ] ℝ) (u v : V) : V →L[ℝ] V :=
  (ContinuousLinearMap.id ℝ V - ψ.smulRight v).comp
    (ContinuousLinearMap.id ℝ V - E.smulRight u)

theorem deflOp_apply (E ψ : V →L[ℝ] ℝ) (u v x : V) :
    deflOp E ψ u v x = (x - E x • u) - ψ (x - E x • u) • v := rfl

theorem pow_succ_apply (D : V →L[ℝ] V) (n : ℕ) (x : V) : (D ^ (n + 1)) x = D ((D ^ n) x) := by
  rw [pow_succ']; rfl

theorem pow_succ_apply' (D : V →L[ℝ] V) (n : ℕ) (x : V) : (D ^ (n + 1)) x = (D ^ n) (D x) := by
  rw [pow_succ]; rfl

/-- Powers of `D` decay like `ρⁿ` as soon as a similarity `R D S` (with `S R = 1`) has norm at
most `ρ`. -/
theorem pow_bound_of_conj (D R S : V →L[ℝ] V) {ρ r0 s0 : ℝ} (hSR : ∀ x, S (R x) = x)
    (hρ : ∀ y, ‖R (D (S y))‖ ≤ ρ * ‖y‖) (hρ0 : 0 ≤ ρ) (hR : ∀ x, ‖R x‖ ≤ r0 * ‖x‖)
    (hS : ∀ x, ‖S x‖ ≤ s0 * ‖x‖) (hs0 : 0 ≤ s0) (n : ℕ) (x : V) :
    ‖(D ^ n) x‖ ≤ s0 * r0 * ρ ^ n * ‖x‖ := by
  have key : ∀ n : ℕ, ‖R ((D ^ n) x)‖ ≤ ρ ^ n * ‖R x‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ_apply]
      have h1 := hρ (R ((D ^ n) x))
      rw [hSR] at h1
      calc ‖R (D ((D ^ n) x))‖ ≤ ρ * ‖R ((D ^ n) x)‖ := h1
        _ ≤ ρ * (ρ ^ n * ‖R x‖) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (n + 1) * ‖R x‖ := by ring
  have h2 := hS (R ((D ^ n) x))
  rw [hSR] at h2
  have h3 : ρ ^ n * ‖R x‖ ≤ ρ ^ n * (r0 * ‖x‖) :=
    mul_le_mul_of_nonneg_left (hR x) (pow_nonneg hρ0 n)
  calc ‖(D ^ n) x‖ ≤ s0 * ‖R ((D ^ n) x)‖ := h2
    _ ≤ s0 * (ρ ^ n * (r0 * ‖x‖)) := mul_le_mul_of_nonneg_left ((key n).trans h3) hs0
    _ = s0 * r0 * ρ ^ n * ‖x‖ := by ring

/-- **Hyperbolic splitting.**  If the deflated operator contracts at rate `ρ < δ`, there is an
exact left eigenfunctional `φ` for `δ`, and `L` contracts at rate `ρ` on `ker E ∩ ker φ`. -/
theorem hyperbolic_splitting (L : V →L[ℝ] V) (E ψ : V →L[ℝ] ℝ) (u v : V)
    {δ μ ρ C₀ Ψ Λ Vn : ℝ}
    (hLv : L v = δ • v) (hEL : ∀ x, E (L x) = μ * E x) (hEv : E v = 0) (hEu : E u = 1)
    (hψv : ψ v = 1) (hδμ : δ ≠ μ) (hρ0 : 0 ≤ ρ) (hρδ : ρ < δ) (hC₀ : 0 ≤ C₀)
    (hD : ∀ (n : ℕ) (x : V), ‖(((deflOp E ψ u v).comp L) ^ n) x‖ ≤ C₀ * ρ ^ n * ‖x‖)
    (hΨ : ∀ x, |ψ x| ≤ Ψ * ‖x‖) (hΨ0 : 0 ≤ Ψ) (hΛ : ∀ x, ‖L x‖ ≤ Λ * ‖x‖) (hΛ0 : 0 ≤ Λ)
    (hV : ‖v‖ ≤ Vn) :
    ∃ φ : V →L[ℝ] ℝ, φ v = 1 ∧ (∀ x, φ (L x) = δ * φ x) ∧
      ∀ x, E x = 0 → φ x = 0 → ∀ n : ℕ,
        ‖(L ^ n) x‖ ≤ (1 + Ψ * Λ * C₀ / (δ - ρ) * Vn) * C₀ * (1 + Ψ * Vn) * ρ ^ n * ‖x‖ := by
  have hδ0 : 0 < δ := lt_of_le_of_lt hρ0 hρδ
  have hδne : δ ≠ 0 := hδ0.ne'
  have hVn0 : 0 ≤ Vn := (norm_nonneg v).trans hV
  obtain ⟨D, hDdef⟩ : ∃ D : V →L[ℝ] V, D = (deflOp E ψ u v).comp L := ⟨_, rfl⟩
  rw [← hDdef] at hD
  have hDx : ∀ x, D x = (L x - E (L x) • u) - ψ (L x - E (L x) • u) • v := by
    intro x; rw [hDdef]; rfl
  have hED : ∀ x, E (D x) = 0 := by
    intro x
    rw [hDx]
    simp [hEu, hEv]
  have hLk : ∀ k, E k = 0 → L k = D k + ψ (L k) • v := by
    intro k hk
    rw [hDx, hEL, hk]
    simp
  have hEDn : ∀ (n : ℕ) (k : V), E k = 0 → E ((D ^ n) k) = 0 := by
    intro n k hk
    cases n with
    | zero => simpa using hk
    | succ n => rw [pow_succ_apply]; exact hED _
  -- the series defining the graph functional
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = ρ / δ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hqdef]; positivity
  have hq1 : q < 1 := by rw [hqdef, div_lt_one hδ0]; exact hρδ
  obtain ⟨a, hadef⟩ : ∃ a : ℕ → V → ℝ, ∀ i x, a i x = (δ⁻¹) ^ (i + 1) * ψ (L ((D ^ i) x)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ, K1 = δ⁻¹ * (Ψ * Λ * C₀) := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by rw [hK1def]; positivity
  have habound : ∀ i x, ‖a i x‖ ≤ K1 * ‖x‖ * q ^ i := by
    intro i x
    rw [hadef, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hδ0)]
    have h1 : |ψ (L ((D ^ i) x))| ≤ Ψ * (Λ * (C₀ * ρ ^ i * ‖x‖)) :=
      (hΨ _).trans (mul_le_mul_of_nonneg_left
        ((hΛ _).trans (mul_le_mul_of_nonneg_left (hD i x) hΛ0)) hΨ0)
    have h2 : (δ⁻¹) ^ (i + 1) * |ψ (L ((D ^ i) x))|
        ≤ (δ⁻¹) ^ (i + 1) * (Ψ * (Λ * (C₀ * ρ ^ i * ‖x‖))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [hK1def, hqdef, div_pow, div_eq_mul_inv, ← inv_pow]
    ring
  have hgeom : ∀ x : V, HasSum (fun i : ℕ => K1 * ‖x‖ * q ^ i) (K1 * ‖x‖ * (1 - q)⁻¹) :=
    fun x => (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  have hasum : ∀ x, Summable fun i => a i x :=
    fun x => Summable.of_norm_bounded (hgeom x).summable (fun i => habound i x)
  obtain ⟨Kc, hKcdef⟩ : ∃ Kc : ℝ, Kc = Ψ * Λ * C₀ / (δ - ρ) := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by
    rw [hKcdef]
    exact div_nonneg (by positivity) (by linarith)
  have hKq : K1 * (1 - q)⁻¹ = Kc := by
    rw [hK1def, hKcdef, hqdef]
    have h1 : δ - ρ ≠ 0 := by linarith
    have h2 : 1 - ρ / δ ≠ 0 := by
      have : 1 - ρ / δ = (δ - ρ) / δ := by field_simp
      rw [this]; exact div_ne_zero h1 hδne
    field_simp
  have hcbound : ∀ x, ‖-∑' i, a i x‖ ≤ Kc * ‖x‖ := by
    intro x
    rw [norm_neg]
    have h := tsum_of_norm_bounded (hgeom x) (fun i => habound i x)
    have e : K1 * ‖x‖ * (1 - q)⁻¹ = Kc * ‖x‖ := by rw [← hKq]; ring
    rwa [e] at h
  obtain ⟨c, hc⟩ : ∃ c : V →L[ℝ] ℝ, ∀ x, c x = -∑' i, a i x := by
    refine ⟨LinearMap.mkContinuous
      { toFun := fun x => -∑' i, a i x
        map_add' := fun x y => by
          have h : (fun i => a i (x + y)) = fun i => a i x + a i y := by
            funext i; rw [hadef, hadef, hadef, map_add, map_add, map_add]; ring
          rw [h, (hasum x).tsum_add (hasum y)]; ring
        map_smul' := fun r x => by
          have h : (fun i => a i (r • x)) = fun i => r * a i x := by
            funext i; rw [hadef, hadef, map_smul, map_smul, map_smul, smul_eq_mul]; ring
          rw [h, tsum_mul_left]; simp } Kc hcbound, fun x => rfl⟩
  have hcn : ∀ x, |c x| ≤ Kc * ‖x‖ := by
    intro x; rw [hc, ← Real.norm_eq_abs]; exact hcbound x
  have hcD : ∀ x, c (D x) = δ * c x + ψ (L x) := by
    intro x
    have h1 := (hasum x).tsum_eq_zero_add
    have h2 : (fun i : ℕ => a (i + 1) x) = fun i => δ⁻¹ * a i (D x) := by
      funext i
      rw [hadef, hadef, pow_succ_apply' D i x]
      ring
    have h3 : a 0 x = δ⁻¹ * ψ (L x) := by rw [hadef]; simp
    rw [h2, tsum_mul_left, h3] at h1
    rw [hc, hc, h1]
    field_simp
    ring
  -- the left eigenfunctional on `ker E`
  obtain ⟨φK, hφK⟩ : ∃ φK : V →L[ℝ] ℝ, ∀ x, φK x = ψ x - c (x - ψ x • v) :=
    ⟨ψ - c.comp (ContinuousLinearMap.id ℝ V - ψ.smulRight v), fun x => rfl⟩
  have hφKL : ∀ x, E x = 0 → φK (L x) = δ * φK x := by
    intro x hx
    obtain ⟨k, hk⟩ : ∃ k, k = x - ψ x • v := ⟨_, rfl⟩
    have hEk : E k = 0 := by rw [hk]; simp [hx, hEv]
    have hLx : L x = D k + (ψ (L k) + ψ x * δ) • v := by
      have e1 : x = k + ψ x • v := by rw [hk]; abel
      have e2 : L x = L k + ψ x • L v := by
        conv_lhs => rw [e1]
        rw [map_add, map_smul]
      have h := hLk k hEk
      rw [e2, hLv, smul_smul, add_smul, ← add_assoc, ← h]
    have hψDk : ψ (D k) = 0 := by rw [hDx]; simp [hψv]
    have hψLx : ψ (L x) = ψ (L k) + ψ x * δ := by
      rw [hLx, map_add, map_smul, hψDk, hψv]; simp
    have e3 : L x - ψ (L x) • v = D k := by rw [hψLx, hLx]; abel
    rw [hφK, hφK, e3, hψLx, hcD, ← hk]
    ring
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = φK (L u - μ • u) / (δ - μ) := ⟨_, rfl⟩
  have hδμ' : δ - μ ≠ 0 := sub_ne_zero.mpr hδμ
  obtain ⟨φ, hφ⟩ : ∃ φ : V →L[ℝ] ℝ, ∀ x, φ x = φK (x - E x • u) + γ * E x :=
    ⟨φK.comp (ContinuousLinearMap.id ℝ V - E.smulRight u) + γ • E, fun x => rfl⟩
  have hc0 : c 0 = 0 := map_zero c
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [hφ, hEv, zero_smul, sub_zero, mul_zero, add_zero, hφK, hψv, one_smul, sub_self, hc0,
      sub_zero]
  · intro x
    obtain ⟨x0, hx0⟩ : ∃ x0, x0 = x - E x • u := ⟨_, rfl⟩
    have hEx0 : E x0 = 0 := by rw [hx0]; simp [hEu]
    have e1 : L x - E (L x) • u = L x0 + E x • (L u - μ • u) := by
      rw [hEL, hx0, map_sub, map_smul, smul_sub, smul_smul, mul_comm (E x) μ]
      abel
    have e2 : φK (L u - μ • u) = γ * (δ - μ) := by rw [hγ]; field_simp
    rw [hφ, hφ, e1, map_add, map_smul, hφKL x0 hEx0, hEL, ← hx0, e2, smul_eq_mul]
    ring
  · intro x hEx hφx n
    obtain ⟨k, hk⟩ : ∃ k, k = x - ψ x • v := ⟨_, rfl⟩
    have hEk : E k = 0 := by rw [hk]; simp [hEx, hEv]
    have hψx : ψ x = c k := by
      have h := hφx
      rw [hφ, hEx, zero_smul, sub_zero, mul_zero, add_zero, hφK, ← hk] at h
      linarith
    have hxk : x = k + c k • v := by rw [← hψx, hk]; abel
    have hpow : ∀ n : ℕ, (L ^ n) x = (D ^ n) k + c ((D ^ n) k) • v := by
      intro n
      induction n with
      | zero => simpa using hxk
      | succ n ih =>
        rw [pow_succ_apply, ih, map_add, map_smul, hLv, hLk _ (hEDn n k hEk), pow_succ_apply,
          hcD, add_smul, smul_smul, mul_comm δ]
        abel
    have hkn : ‖k‖ ≤ (1 + Ψ * Vn) * ‖x‖ := by
      rw [hk]
      have h1 := norm_sub_le x (ψ x • v)
      rw [norm_smul, Real.norm_eq_abs] at h1
      have h2 : |ψ x| * ‖v‖ ≤ Ψ * ‖x‖ * Vn :=
        mul_le_mul (hΨ x) hV (norm_nonneg _) (by positivity)
      nlinarith
    have hDk : ‖(D ^ n) k‖ ≤ C₀ * ρ ^ n * ((1 + Ψ * Vn) * ‖x‖) :=
      (hD n k).trans (mul_le_mul_of_nonneg_left hkn (by positivity))
    have hcv : ‖c ((D ^ n) k) • v‖ ≤ Kc * ‖(D ^ n) k‖ * Vn := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hcn _) hV (norm_nonneg _) (by positivity)
    rw [hpow n, ← hKcdef]
    have h3 := norm_add_le ((D ^ n) k) (c ((D ^ n) k) • v)
    have h4 : ‖(D ^ n) k‖ + Kc * ‖(D ^ n) k‖ * Vn = (1 + Kc * Vn) * ‖(D ^ n) k‖ := by ring
    have h5 : (1 + Kc * Vn) * ‖(D ^ n) k‖
        ≤ (1 + Kc * Vn) * (C₀ * ρ ^ n * ((1 + Ψ * Vn) * ‖x‖)) :=
      mul_le_mul_of_nonneg_left hDk (by positivity)
    calc ‖(D ^ n) k + c ((D ^ n) k) • v‖ ≤ ‖(D ^ n) k‖ + Kc * ‖(D ^ n) k‖ * Vn := by linarith
      _ = (1 + Kc * Vn) * ‖(D ^ n) k‖ := h4
      _ ≤ (1 + Kc * Vn) * (C₀ * ρ ^ n * ((1 + Ψ * Vn) * ‖x‖)) := h5
      _ = (1 + Kc * Vn) * C₀ * (1 + Ψ * Vn) * ρ ^ n * ‖x‖ := by ring

/-! ### Spectral consequences of a splitting -/

/-- With the splitting, every generalised eigenvector of `L` for `δ` is a multiple of `v`:
`δ` is an algebraically simple eigenvalue. -/
theorem gen_eigenspace_eq_span (L : V →L[ℝ] V) (E φ : V →L[ℝ] ℝ) (v : V) {δ μ ρ C : ℝ}
    (hLv : L v = δ • v) (hEL : ∀ x, E (L x) = μ * E x) (hEv : E v = 0) (hφv : φ v = 1)
    (hφL : ∀ x, φ (L x) = δ * φ x) (hδμ : δ ≠ μ) (hρ0 : 0 ≤ ρ) (hρδ : ρ < δ)
    (hW : ∀ x, E x = 0 → φ x = 0 → ∀ n : ℕ, ‖(L ^ n) x‖ ≤ C * ρ ^ n * ‖x‖)
    (m : ℕ) (x : V) (hx : ((L - δ • ContinuousLinearMap.id ℝ V) ^ m) x = 0) : x = φ x • v := by
  obtain ⟨N, hN⟩ : ∃ N : V →L[ℝ] V, N = L - δ • ContinuousLinearMap.id ℝ V := ⟨_, rfl⟩
  rw [← hN] at hx
  have hNx : ∀ y, N y = L y - δ • y := by intro y; rw [hN]; rfl
  have hEN : ∀ (m : ℕ) (y : V), E ((N ^ m) y) = (μ - δ) ^ m * E y := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [pow_succ_apply, hNx, map_sub, map_smul, hEL, ih, smul_eq_mul]
      ring
  have hNv : ∀ m : ℕ, (N ^ (m + 1)) v = 0 := by
    intro m
    rw [pow_succ_apply', hNx, hLv, sub_self, map_zero]
  have hEx : E x = 0 := by
    have h := hEN m x
    rw [hx, map_zero] at h
    have hne : (μ - δ) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr (Ne.symm hδμ))
    exact (mul_eq_zero.mp h.symm).resolve_left hne
  -- on `W`, a generalised eigenvector for `δ` vanishes
  have hWzero : ∀ (m : ℕ) (w : V), E w = 0 → φ w = 0 → (N ^ m) w = 0 → w = 0 := by
    intro m
    induction m with
    | zero => intro w _ _ h; simpa using h
    | succ m ih =>
      intro w hEw hφw h
      rw [pow_succ_apply'] at h
      have hE1 : E (N w) = 0 := by rw [hNx, map_sub, map_smul, hEL, hEw]; simp
      have hφ1 : φ (N w) = 0 := by rw [hNx, map_sub, map_smul, hφL, hφw]; simp
      have hNw : N w = 0 := ih (N w) hE1 hφ1 h
      have hLw : L w = δ • w := by rw [hNx] at hNw; exact sub_eq_zero.mp hNw
      have hpow : ∀ n : ℕ, (L ^ n) w = δ ^ n • w := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn => rw [pow_succ_apply, ihn, map_smul, hLw, smul_smul, pow_succ]
      by_contra hw0
      refine no_decay_of_growth (norm_pos_iff.mpr hw0) hρ0 hρδ (C := C) fun n => ?_
      have h1 := hW w hEw hφw n
      rw [hpow, norm_smul, Real.norm_eq_abs, abs_pow,
        abs_of_pos (lt_of_le_of_lt hρ0 hρδ)] at h1
      exact h1
  obtain ⟨w, hw⟩ : ∃ w, w = x - φ x • v := ⟨_, rfl⟩
  have hEw : E w = 0 := by rw [hw]; simp [hEx, hEv]
  have hφw : φ w = 0 := by rw [hw]; simp [hφv]
  have hNw : (N ^ m) w = 0 := by
    cases m with
    | zero =>
      have hx0 : x = 0 := by simpa using hx
      rw [hw, hx0]; simp
    | succ m => rw [hw, map_sub, map_smul, hx, hNv, smul_zero, sub_zero]
  have := hWzero m w hEw hφw hNw
  rw [hw] at this
  exact sub_eq_zero.mp this

/-- With the splitting, a real eigenvalue of `L` of modulus `> ρ` is `μ` or `δ`. -/
theorem eigenvalue_cases (L : V →L[ℝ] V) (E φ : V →L[ℝ] ℝ) {δ μ ρ C : ℝ}
    (hEL : ∀ x, E (L x) = μ * E x) (hφL : ∀ x, φ (L x) = δ * φ x) (hρ0 : 0 ≤ ρ)
    (hW : ∀ x, E x = 0 → φ x = 0 → ∀ n : ℕ, ‖(L ^ n) x‖ ≤ C * ρ ^ n * ‖x‖)
    {z : ℝ} {x : V} (hx : x ≠ 0) (hLx : L x = z • x) (hz : ρ < |z|) : z = μ ∨ z = δ := by
  by_contra hcon
  rw [not_or] at hcon
  have hEx : E x = 0 := by
    have h := hEL x
    rw [hLx, map_smul, smul_eq_mul] at h
    have h2 : (z - μ) * E x = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hcon.1)
  have hφx : φ x = 0 := by
    have h := hφL x
    rw [hLx, map_smul, smul_eq_mul] at h
    have h2 : (z - δ) * φ x = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hcon.2)
  have hpow : ∀ n : ℕ, (L ^ n) x = z ^ n • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn => rw [pow_succ_apply, ihn, map_smul, hLx, smul_smul, pow_succ]
  refine no_decay_of_growth (norm_pos_iff.mpr hx) hρ0 hz (C := C) fun n => ?_
  have h1 := hW x hEx hφx n
  rw [hpow, norm_smul, Real.norm_eq_abs, abs_pow] at h1
  exact h1

/-- A functional with `ℓ ∘ L = c • ℓ` vanishes on the real and imaginary parts `x`, `y` of an
eigenvector `x + i y` of (the complexification of) `L` for an eigenvalue `z ≠ c`. -/
theorem functional_pair_zero (L : V →L[ℝ] V) (ℓ : V →L[ℝ] ℝ) {c : ℝ}
    (hℓ : ∀ x, ℓ (L x) = c * ℓ x) {z : ℂ} {x y : V} (hLx : L x = z.re • x - z.im • y)
    (hLy : L y = z.im • x + z.re • y) (hz : z ≠ (c : ℂ)) : ℓ x = 0 ∧ ℓ y = 0 := by
  have h1 := hℓ x
  have h2 := hℓ y
  rw [hLx, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
  rw [hLy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  have hne : (c - z.re) ^ 2 + z.im ^ 2 ≠ 0 := by
    intro h0
    have ha : (c - z.re) ^ 2 = 0 := by nlinarith [sq_nonneg (c - z.re), sq_nonneg z.im]
    have hb : z.im ^ 2 = 0 := by nlinarith [sq_nonneg (c - z.re), sq_nonneg z.im]
    have ha' : c - z.re = 0 := by simpa using ha
    have hb' : z.im = 0 := by simpa using hb
    exact hz (Complex.ext (by simp; linarith) (by simpa using hb'))
  have e1 : ((c - z.re) ^ 2 + z.im ^ 2) * ℓ x = 0 := by
    linear_combination (-(c - z.re)) * h1 + z.im * h2
  have e2 : ((c - z.re) ^ 2 + z.im ^ 2) * ℓ y = 0 := by
    linear_combination (-(c - z.re)) * h2 - z.im * h1
  exact ⟨(mul_eq_zero.mp e1).resolve_left hne, (mul_eq_zero.mp e2).resolve_left hne⟩

/-- With the splitting, a complex eigenvalue `z` of `L` (given by the real and imaginary parts
`x`, `y` of an eigenvector `x + i y` of the complexification) of modulus `> ρ` is `μ` or `δ`. -/
theorem complex_eigenvalue_cases (L : V →L[ℝ] V) (E φ : V →L[ℝ] ℝ) {δ μ ρ C : ℝ}
    (hEL : ∀ x, E (L x) = μ * E x) (hφL : ∀ x, φ (L x) = δ * φ x) (hρ0 : 0 ≤ ρ)
    (hW : ∀ x, E x = 0 → φ x = 0 → ∀ n : ℕ, ‖(L ^ n) x‖ ≤ C * ρ ^ n * ‖x‖)
    {z : ℂ} {x y : V} (hxy : x ≠ 0 ∨ y ≠ 0) (hLx : L x = z.re • x - z.im • y)
    (hLy : L y = z.im • x + z.re • y) (hz : ρ < ‖z‖) : z = (μ : ℂ) ∨ z = (δ : ℂ) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hEx, hEy⟩ := functional_pair_zero L E hEL hLx hLy hcon.1
  obtain ⟨hφx, hφy⟩ := functional_pair_zero L φ hφL hLx hLy hcon.2
  have hpow : ∀ n : ℕ, (L ^ n) x = (z ^ n).re • x - (z ^ n).im • y
      ∧ (L ^ n) y = (z ^ n).im • x + (z ^ n).re • y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨ihx, ihy⟩ := ih
      constructor
      · rw [pow_succ_apply, ihx, map_sub, map_smul, map_smul, hLx, hLy, pow_succ,
          Complex.mul_re, Complex.mul_im]
        module
      · rw [pow_succ_apply, ihy, map_add, map_smul, map_smul, hLx, hLy, pow_succ,
          Complex.mul_re, Complex.mul_im]
        module
  have hapos : 0 < ‖x‖ + ‖y‖ := by
    rcases hxy with h | h
    · have := norm_pos_iff.mpr h
      linarith [norm_nonneg y]
    · have := norm_pos_iff.mpr h
      linarith [norm_nonneg x]
  refine no_decay_of_growth hapos hρ0 hz (C := 2 * C) fun n => ?_
  obtain ⟨hx, hy⟩ := hpow n
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (z ^ n).re := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (z ^ n).im := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ‖z‖ ^ n := ⟨_, rfl⟩
  rw [← hp, ← hq] at hx hy
  have hm0 : 0 < m := by rw [hm]; exact pow_pos (lt_of_le_of_lt hρ0 hz) n
  have hmn : ‖z ^ n‖ = m := by rw [hm, norm_pow]
  have hsq : p ^ 2 + q ^ 2 = m ^ 2 := by
    rw [← hmn, hp, hq, Complex.sq_norm, Complex.normSq_apply]; ring
  have hpm : |p| ≤ m := by rw [hp, ← hmn]; exact Complex.abs_re_le_norm _
  have hqm : |q| ≤ m := by rw [hq, ← hmn]; exact Complex.abs_im_le_norm _
  have hXn := hW x hEx hφx n
  have hYn := hW y hEy hφy n
  have ex : (m ^ 2) • x = p • (L ^ n) x + q • (L ^ n) y := by
    rw [hx, hy, ← hsq]; module
  have ey : (m ^ 2) • y = p • (L ^ n) y - q • (L ^ n) x := by
    rw [hx, hy, ← hsq]; module
  have hm2 : (0 : ℝ) ≤ m ^ 2 := by positivity
  have bx : m ^ 2 * ‖x‖ ≤ m * (C * ρ ^ n * ‖x‖) + m * (C * ρ ^ n * ‖y‖) := by
    have h := congrArg norm ex
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm2] at h
    rw [h]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hpm hXn (norm_nonneg _) hm0.le
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hqm hYn (norm_nonneg _) hm0.le
  have by' : m ^ 2 * ‖y‖ ≤ m * (C * ρ ^ n * ‖y‖) + m * (C * ρ ^ n * ‖x‖) := by
    have h := congrArg norm ey
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm2] at h
    rw [h]
    refine (_root_.norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hpm hYn (norm_nonneg _) hm0.le
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hqm hXn (norm_nonneg _) hm0.le
  have hfin : m * (m * (‖x‖ + ‖y‖)) ≤ m * (2 * C * ρ ^ n * (‖x‖ + ‖y‖)) := by nlinarith
  rw [← hm]
  exact le_of_mul_le_mul_left hfin hm0

end Splitting

end Feigenbaum
