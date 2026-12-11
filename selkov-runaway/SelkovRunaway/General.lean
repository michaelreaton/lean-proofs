module

public import SelkovRunaway.Instance

@[expose] public section

/-!
# Runaway solutions of the Selkov model for general rate constants

`SelkovRunaway/Instance.lean` treats one numerical instance.  Here the rate constants
are arbitrary positive numbers, the total enzyme `E` is any positive number and
the cooperativity `γ` is any natural number `≥ 2`.  Under the single condition

```
k₁ v₁ < k₋₃ (k₋₁ + k₂)
```

there is an explicit region of initial conditions from which the substrate
grows without bound while product and active enzyme decay
(`selkov_runaway_general`, `exists_unbounded_positive_solution`).

With `x = s₁`, `y = s₂`, `b = x₁`, `c = x₂` the region is described by four
positive constants `θ, g, w, X`:

```
x > X,   x (b + c) - θ b ≤ g,   x y ≤ w,   y, b, c > 0,   e + b + c = E.
```

`Admissible` lists the polynomial inequalities the constants must satisfy;
`exists_admissible` shows that they can be satisfied when the condition above
holds.  (The converse, that admissible constants force the condition, follows
from the fields of `Admissible` but is not stated as a theorem.)

A separate, elementary fact is also recorded: if `k₂ ≥ 0` and the supply `v₁`
exceeds the maximal turnover `k₂ E`, then for every natural `γ` the substrate
of every forward solution with `x₁ ≥ 0` and `e ≥ 0` on `[0, ∞)` tends to infinity
(`IsForwardSolution.tendsto_atTop_of_supply_gt`).
-/

noncomputable section

namespace SelkovRunaway

open Metric Set Filter
open scoped Topology
open SelkovRunaway.Barrier
open SelkovRunaway.OdeFiniteHorizon
open SelkovRunaway.OdeTrappingRegion

/-! ## Right-hand sides and barrier functions -/

/-- Right-hand side of the `s₁` equation. -/
def gX (r : Rates) (x b c : ℝ) : ℝ := r.v₁ - r.k₁ * x * b + r.km₁ * c

/-- Right-hand side of the `s₂` equation. -/
def gY (r : Rates) (γ : ℕ) (y b c e : ℝ) : ℝ :=
  r.k₂ * c - γ * r.k₃ * y ^ γ * e + γ * r.km₃ * b - r.v₂ * y

/-- Right-hand side of the `x₁` equation. -/
def gB (r : Rates) (γ : ℕ) (x y b c e : ℝ) : ℝ :=
  -(r.k₁ * x * b) + (r.km₁ + r.k₂) * c + r.k₃ * y ^ γ * e - r.km₃ * b

/-- Right-hand side of the `x₂` equation. -/
def gC (r : Rates) (x b c : ℝ) : ℝ := r.k₁ * x * b - (r.km₁ + r.k₂) * c

/-- Right-hand side of the `e` equation. -/
def gE (r : Rates) (γ : ℕ) (y b e : ℝ) : ℝ := -(r.k₃ * y ^ γ * e) + r.km₃ * b

theorem gE_add_gB_add_gC (r : Rates) (γ : ℕ) (x y b c e : ℝ) :
    gE r γ y b e + gB r γ x y b c e + gC r x b c = 0 := by
  unfold gE gB gC
  ring

theorem gX_add_gC (r : Rates) (x b c : ℝ) :
    gX r x b c + gC r x b c = r.v₁ - r.k₂ * c := by
  unfold gX gC
  ring

/-- The constants of a trapping region: total enzyme `E`, the weight `θ` in
the first barrier, the two barrier levels `g`, `w` and the substrate
threshold `X`. -/
structure Region where
  E : ℝ
  θ : ℝ
  g : ℝ
  w : ℝ
  X : ℝ

/-- First barrier function, `x (b + c) - θ b`. -/
def L1 (R : Region) (x b c : ℝ) : ℝ := x * (b + c) - R.θ * b

/-- Second barrier function, `x y`. -/
def L2 (x y : ℝ) : ℝ := x * y

/-- Derivative of `L1` along the flow. -/
def L1dot (r : Rates) (γ : ℕ) (R : Region) (x y b c e : ℝ) : ℝ :=
  gX r x b c * (b + c) + x * (gB r γ x y b c e + gC r x b c)
    - R.θ * gB r γ x y b c e

/-- Derivative of `L2` along the flow. -/
def L2dot (r : Rates) (γ : ℕ) (x y b c e : ℝ) : ℝ :=
  gX r x b c * y + x * gY r γ y b c e

/-- The inequalities between rate constants and region constants under which
the region is trapping.  All are polynomial; `hm₁` and `hm₂` say that `θ`
lies strictly between `v₁ / (k₋₁ + k₂)` and `k₋₃ / k₁`. -/
structure Admissible (r : Rates) (γ : ℕ) (R : Region) : Prop where
  v₁_pos : 0 < r.v₁
  k₁_pos : 0 < r.k₁
  km₁_pos : 0 < r.km₁
  k₂_pos : 0 < r.k₂
  k₃_pos : 0 < r.k₃
  km₃_pos : 0 < r.km₃
  v₂_pos : 0 < r.v₂
  hγ : 2 ≤ γ
  hE : 0 < R.E
  hθ : 0 < R.θ
  hg : 0 < R.g
  hw : 0 < R.w
  hX : 0 < R.X
  hm₁ : R.θ * r.k₁ < r.km₃
  hm₂ : r.v₁ < R.θ * (r.km₁ + r.k₂)
  hX₁ : 2 * R.θ ≤ R.X
  hX₂ : R.θ * (r.km₃ + (r.km₁ + r.k₂)) ≤ (r.km₃ - R.θ * r.k₁) * R.X
  hX₃ : 16 * R.g * r.km₁ ≤ (R.θ * (r.km₁ + r.k₂) - r.v₁) * R.X
  hX₄ : 4 * R.g ≤ R.X * R.E
  hX₅ : 2 * R.w ≤ R.X
  hX₆ : 2 * (r.v₁ + r.km₁ * R.E) < r.v₂ * R.X
  hg₁ : 16 * r.k₃ * R.E * R.w ^ 2 ≤ (R.θ * (r.km₁ + r.k₂) - r.v₁) * R.g
  hg₂ : 8 * r.k₁ * R.g ≤ r.v₁
  hw₁ : 8 * (r.k₂ + γ * r.km₃) * R.g ≤ r.v₂ * R.w

section Pointwise

variable {r : Rates} {γ : ℕ} {R : Region} {x y b c e : ℝ}

/-- For admissible constants, `x ≥ X` and `b, c ≥ 0`: if the first barrier
satisfies `L₁ ≤ B` then `x (b + c) ≤ 2 B`. -/
theorem Admissible.x_mul_mass_le (A : Admissible r γ R) {B : ℝ} (hx : R.X ≤ x)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hL : L1 R x b c ≤ B) : x * (b + c) ≤ 2 * B := by
  unfold L1 at hL
  have h1 : 0 ≤ (x - 2 * R.θ) * (b + c) :=
    mul_nonneg (by linarith [A.hX₁]) (by linarith)
  have h2 : 0 ≤ R.θ * c := mul_nonneg A.hθ.le hc
  nlinarith [h1, h2]

theorem Admissible.mass_le (A : Admissible r γ R) (hx : R.X ≤ x) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hL : L1 R x b c ≤ 2 * R.g) : b + c ≤ R.E := by
  have h1 := A.x_mul_mass_le hx hb hc hL
  have hxpos : 0 < x := lt_of_lt_of_le A.hX hx
  have h2 : R.X * R.E ≤ x * R.E := mul_le_mul_of_nonneg_right hx A.hE.le
  have h3 : x * (b + c) ≤ x * R.E := by linarith [A.hX₄]
  exact le_of_mul_le_mul_left h3 hxpos

theorem Admissible.y_le_one (A : Admissible r γ R) (hx : R.X ≤ x)
    (hL : L2 x y ≤ 2 * R.w) : y ≤ 1 := by
  unfold L2 at hL
  by_contra hcon
  have hy : 1 < y := not_le.mp hcon
  have hxpos : 0 < x := lt_of_lt_of_le A.hX hx
  have h1 : x * 1 < x * y := mul_lt_mul_of_pos_left hy hxpos
  linarith [A.hX₅]

/-- The auxiliary closed region in which the pointwise estimates hold: the
trapping region with both barrier levels doubled and positivity relaxed. -/
structure OuterG (R : Region) (x y b c e : ℝ) : Prop where
  hx : R.X ≤ x
  hy : 0 ≤ y
  hb : 0 ≤ b
  hc : 0 ≤ c
  hcons : e + b + c = R.E
  hL1 : L1 R x b c ≤ 2 * R.g
  hL2 : L2 x y ≤ 2 * R.w

namespace OuterG

theorem x_pos (h : OuterG R x y b c e) (A : Admissible r γ R) : 0 < x :=
  lt_of_lt_of_le A.hX h.hx

theorem x_mass (h : OuterG R x y b c e) (A : Admissible r γ R) :
    x * (b + c) ≤ 4 * R.g := by
  have := A.x_mul_mass_le h.hx h.hb h.hc h.hL1
  linarith

theorem e_nonneg (h : OuterG R x y b c e) (A : Admissible r γ R) : 0 ≤ e := by
  have := A.mass_le h.hx h.hb h.hc h.hL1
  linarith [h.hcons]

theorem e_le (h : OuterG R x y b c e) : e ≤ R.E := by
  linarith [h.hcons, h.hb, h.hc]

theorem c_le (h : OuterG R x y b c e) (A : Admissible r γ R) : c ≤ R.E := by
  have := A.mass_le h.hx h.hb h.hc h.hL1
  linarith [h.hb]

/-- For admissible constants and a state in the auxiliary outer region, the
substrate increases at least at half the supply rate. -/
theorem gX_lower (h : OuterG R x y b c e) (A : Admissible r γ R) :
    r.v₁ / 2 ≤ gX r x b c := by
  have hxpos := h.x_pos A
  have h1 := h.x_mass A
  have h2 : 0 ≤ x * c := mul_nonneg hxpos.le h.hc
  have h3 : r.k₁ * (x * b) ≤ r.k₁ * (4 * R.g) :=
    mul_le_mul_of_nonneg_left (by nlinarith [h1, h2]) A.k₁_pos.le
  have h4 : 0 ≤ r.km₁ * c := mul_nonneg A.km₁_pos.le h.hc
  unfold gX
  nlinarith [h3, h4, A.hg₂]

/-- **First barrier.**  For admissible constants and a state in the auxiliary
outer region: where `x (b + c) - θ b ≥ g`, the derivative of this quantity is
negative. -/
theorem L1dot_neg (h : OuterG R x y b c e) (A : Admissible r γ R)
    (hG : R.g ≤ L1 R x b c) : L1dot r γ R x y b c e < 0 := by
  have hxpos := h.x_pos A
  have hmass := h.x_mass A
  have he0 := h.e_nonneg A
  have heE := h.e_le
  have hy1 := A.y_le_one h.hx h.hL2
  have ha0 : 0 ≤ b + c := add_nonneg h.hb h.hc
  have hm₁ : 0 < r.km₃ - R.θ * r.k₁ := sub_pos.mpr A.hm₁
  have hm₂ : 0 < R.θ * (r.km₁ + r.k₂) - r.v₁ := sub_pos.mpr A.hm₂
  have hga : R.g ≤ x * (b + c) := by
    have : 0 ≤ R.θ * b := mul_nonneg A.hθ.le h.hb
    unfold L1 at hG
    linarith
  have hapos : 0 < b + c := by
    by_contra hcon
    have h0 : b + c = 0 := le_antisymm (not_lt.mp hcon) ha0
    rw [h0, mul_zero] at hga
    linarith [A.hg]
  have F1 : 0 ≤ r.k₁ * x * b * (b + c) :=
    mul_nonneg (mul_nonneg (mul_nonneg A.k₁_pos.le hxpos.le) h.hb) ha0
  have hY0 : 0 ≤ y ^ γ := pow_nonneg h.hy γ
  have hY2 : y ^ γ ≤ y ^ 2 := pow_le_pow_of_le_one h.hy hy1 A.hγ
  have hQ0 : 0 ≤ r.k₃ * y ^ γ * e :=
    mul_nonneg (mul_nonneg A.k₃_pos.le hY0) he0
  have hQ1 : r.k₃ * y ^ γ * e ≤ r.k₃ * y ^ 2 * R.E :=
    mul_le_mul (mul_le_mul_of_nonneg_left hY2 A.k₃_pos.le) heE he0
      (mul_nonneg A.k₃_pos.le (sq_nonneg y))
  have F2a : 0 ≤ R.θ * (r.k₃ * y ^ γ * e) := mul_nonneg A.hθ.le hQ0
  have F2b : x * (r.k₃ * y ^ γ * e) ≤ x * (r.k₃ * y ^ 2 * R.E) :=
    mul_le_mul_of_nonneg_left hQ1 hxpos.le
  have F3 : 0 ≤ ((r.km₃ - R.θ * r.k₁) * x
      - R.θ * (r.km₃ + (r.km₁ + r.k₂))) * b := by
    refine mul_nonneg ?_ h.hb
    have := mul_le_mul_of_nonneg_left h.hx hm₁.le
    linarith [A.hX₂]
  have hc4 : r.km₁ * c ≤ (R.θ * (r.km₁ + r.k₂) - r.v₁) / 4 := by
    refine le_of_mul_le_mul_left ?_ hxpos
    have h1 : 0 ≤ x * b := mul_nonneg hxpos.le h.hb
    have h2 : r.km₁ * (x * c) ≤ r.km₁ * (4 * R.g) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hmass, h1]) A.km₁_pos.le
    have h3 := mul_le_mul_of_nonneg_left h.hx hm₂.le
    nlinarith [h2, h3, A.hX₃]
  have F4 : r.km₁ * c * (b + c)
      ≤ (R.θ * (r.km₁ + r.k₂) - r.v₁) / 4 * (b + c) :=
    mul_le_mul_of_nonneg_right hc4 ha0
  have hxy0 : 0 ≤ x * y := mul_nonneg hxpos.le h.hy
  have hsq : (x * y) ^ 2 ≤ (2 * R.w) ^ 2 := pow_le_pow_left₀ hxy0 h.hL2 2
  have F5 : x * (r.k₃ * y ^ 2 * R.E)
      ≤ (R.θ * (r.km₁ + r.k₂) - r.v₁) / 4 * (b + c) := by
    refine le_of_mul_le_mul_left ?_ hxpos
    have h2 : r.k₃ * R.E * (x * y) ^ 2 ≤ r.k₃ * R.E * (2 * R.w) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg A.k₃_pos.le A.hE.le)
    have h3 : (R.θ * (r.km₁ + r.k₂) - r.v₁) * R.g
        ≤ (R.θ * (r.km₁ + r.k₂) - r.v₁) * (x * (b + c)) :=
      mul_le_mul_of_nonneg_left hga hm₂.le
    nlinarith [h2, h3, A.hg₁]
  have F6 : 0 < (R.θ * (r.km₁ + r.k₂) - r.v₁) * (b + c) := mul_pos hm₂ hapos
  unfold L1dot gX gB gC
  nlinarith [F1, F2a, F2b, F3, F4, F5, F6]

/-- **Second barrier.**  For admissible constants and a state in the auxiliary
outer region: where `x y ≥ w`, the derivative of `x y` is negative. -/
theorem L2dot_neg (h : OuterG R x y b c e) (A : Admissible r γ R)
    (hG : R.w ≤ L2 x y) : L2dot r γ x y b c e < 0 := by
  have hxpos := h.x_pos A
  have hmass := h.x_mass A
  have he0 := h.e_nonneg A
  have hcE := h.c_le A
  unfold L2 at hG
  have hypos : 0 < y := by
    by_contra hcon
    have h0 : y = 0 := le_antisymm (not_lt.mp hcon) h.hy
    rw [h0, mul_zero] at hG
    linarith [A.hw]
  have hγ0 : (0 : ℝ) ≤ γ := Nat.cast_nonneg γ
  have hM : 0 ≤ r.k₂ + γ * r.km₃ :=
    add_nonneg A.k₂_pos.le (mul_nonneg hγ0 A.km₃_pos.le)
  have hY0 : 0 ≤ y ^ γ := pow_nonneg h.hy γ
  have H1 : 0 ≤ r.k₁ * x * b * y :=
    mul_nonneg (mul_nonneg (mul_nonneg A.k₁_pos.le hxpos.le) h.hb) h.hy
  have H2 : 0 ≤ x * ((γ : ℝ) * r.k₃ * y ^ γ * e) :=
    mul_nonneg hxpos.le
      (mul_nonneg (mul_nonneg (mul_nonneg hγ0 A.k₃_pos.le) hY0) he0)
  have H3 : r.km₁ * c * y ≤ r.km₁ * R.E * y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcE A.km₁_pos.le) h.hy
  have hxb : 0 ≤ x * b := mul_nonneg hxpos.le h.hb
  have hxc : 0 ≤ x * c := mul_nonneg hxpos.le h.hc
  have H4a : 0 ≤ (γ : ℝ) * r.km₃ * (x * c) :=
    mul_nonneg (mul_nonneg hγ0 A.km₃_pos.le) hxc
  have H4b : 0 ≤ r.k₂ * (x * b) := mul_nonneg A.k₂_pos.le hxb
  have H4c : (r.k₂ + γ * r.km₃) * (x * (b + c))
      ≤ (r.k₂ + γ * r.km₃) * (4 * R.g) :=
    mul_le_mul_of_nonneg_left hmass hM
  have H5 : 0 < (r.v₂ * x - 2 * (r.v₁ + r.km₁ * R.E)) * y := by
    refine mul_pos ?_ hypos
    have := mul_le_mul_of_nonneg_left h.hx A.v₂_pos.le
    linarith [A.hX₆]
  have H6 : r.v₂ * R.w ≤ r.v₂ * (x * y) :=
    mul_le_mul_of_nonneg_left hG A.v₂_pos.le
  unfold L2dot gX gY
  nlinarith [H1, H2, H3, H4a, H4b, H4c, H5, H6, A.hw₁]

/-- Lower bound used for positivity of `s₂`. -/
theorem gY_ge (h : OuterG R x y b c e) (A : Admissible r γ R) :
    -((γ * r.k₃ * R.E + r.v₂) * y) ≤ gY r γ y b c e := by
  have he0 := h.e_nonneg A
  have hy1 := A.y_le_one h.hx h.hL2
  have hγ0 : (0 : ℝ) ≤ γ := Nat.cast_nonneg γ
  have hY1 : y ^ γ ≤ y := by
    have h1 := pow_le_pow_of_le_one h.hy hy1
      (show 1 ≤ γ from le_trans (by norm_num) A.hγ)
    simpa using h1
  have h1 : y ^ γ * e ≤ y * R.E := mul_le_mul hY1 h.e_le he0 h.hy
  have h2 : (γ : ℝ) * r.k₃ * (y ^ γ * e) ≤ γ * r.k₃ * (y * R.E) :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hγ0 A.k₃_pos.le)
  have h3 : 0 ≤ r.k₂ * c := mul_nonneg A.k₂_pos.le h.hc
  have h4 : 0 ≤ (γ : ℝ) * r.km₃ * b :=
    mul_nonneg (mul_nonneg hγ0 A.km₃_pos.le) h.hb
  unfold gY
  nlinarith [h2, h3, h4]

/-- Lower bound used for positivity of `x₁`. -/
theorem gB_ge (h : OuterG R x y b c e) (A : Admissible r γ R) :
    -((r.k₁ * x + r.km₃) * b) ≤ gB r γ x y b c e := by
  have h1 : 0 ≤ (r.km₁ + r.k₂) * c :=
    mul_nonneg (add_pos A.km₁_pos A.k₂_pos).le h.hc
  have h2 : 0 ≤ r.k₃ * y ^ γ * e :=
    mul_nonneg (mul_nonneg A.k₃_pos.le (pow_nonneg h.hy γ)) (h.e_nonneg A)
  unfold gB
  nlinarith [h1, h2]

/-- Lower bound used for positivity of `x₂`. -/
theorem gC_ge (h : OuterG R x y b c e) (A : Admissible r γ R) :
    -((r.km₁ + r.k₂) * c) ≤ gC r x b c := by
  have h1 : 0 ≤ r.k₁ * x * b :=
    mul_nonneg (mul_nonneg A.k₁_pos.le (h.x_pos A).le) h.hb
  unfold gC
  linarith

end OuterG

end Pointwise

/-! ## Admissible constants exist -/

/-- Real arithmetic behind `exists_admissible`: under the positivity and
nonnegativity hypotheses below there are positive `g, w, X` satisfying the
listed inequalities.  (In `exists_admissible`, `m₁` and `m₂` are the positive
margins left by the choice of `θ`.) -/
theorem exists_region_constants {m₁ m₂ E M k₃ k₁ v₁ km₁ v₂ a₁ a₂ a₆ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE : 0 < E) (hM : 0 < M) (hk₃ : 0 < k₃)
    (hk₁ : 0 < k₁) (hv₁ : 0 < v₁) (hkm₁ : 0 < km₁) (hv₂ : 0 < v₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₆ : 0 ≤ a₆) :
    ∃ g w X : ℝ, 0 < g ∧ 0 < w ∧ 0 < X ∧ a₁ ≤ X ∧ a₂ ≤ m₁ * X ∧
      16 * g * km₁ ≤ m₂ * X ∧ 4 * g ≤ X * E ∧ 2 * w ≤ X ∧ a₆ < v₂ * X ∧
      16 * k₃ * E * w ^ 2 ≤ m₂ * g ∧ 8 * k₁ * g ≤ v₁ ∧ 8 * M * g ≤ v₂ * w := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 8 * M / v₂ := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  have hρv : v₂ * ρ = 8 * M := by rw [hρ]; field_simp
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 16 * k₃ * E * ρ ^ 2 := ⟨_, rfl⟩
  have hc₁pos : 0 < c₁ := by rw [hc₁]; positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = min (m₂ / c₁) (v₁ / (8 * k₁)) := ⟨_, rfl⟩
  have hgpos : 0 < g := by
    rw [hg]
    exact lt_min (by positivity) (by positivity)
  have hg1 : g * c₁ ≤ m₂ := by
    have : g ≤ m₂ / c₁ := by rw [hg]; exact min_le_left _ _
    exact (le_div_iff₀ hc₁pos).mp this
  have hg2 : g * (8 * k₁) ≤ v₁ := by
    have : g ≤ v₁ / (8 * k₁) := by rw [hg]; exact min_le_right _ _
    exact (le_div_iff₀ (by positivity)).mp this
  obtain ⟨T₂, hT₂⟩ : ∃ T : ℝ, T = a₂ / m₁ := ⟨_, rfl⟩
  have hT₂0 : 0 ≤ T₂ := by rw [hT₂]; positivity
  have hT₂' : m₁ * T₂ = a₂ := by rw [hT₂]; field_simp
  obtain ⟨T₃, hT₃⟩ : ∃ T : ℝ, T = 16 * g * km₁ / m₂ := ⟨_, rfl⟩
  have hT₃0 : 0 ≤ T₃ := by rw [hT₃]; positivity
  have hT₃' : m₂ * T₃ = 16 * g * km₁ := by rw [hT₃]; field_simp
  obtain ⟨T₄, hT₄⟩ : ∃ T : ℝ, T = 4 * g / E := ⟨_, rfl⟩
  have hT₄0 : 0 ≤ T₄ := by rw [hT₄]; positivity
  have hT₄' : T₄ * E = 4 * g := by rw [hT₄]; field_simp
  obtain ⟨T₆, hT₆⟩ : ∃ T : ℝ, T = a₆ / v₂ := ⟨_, rfl⟩
  have hT₆0 : 0 ≤ T₆ := by rw [hT₆]; positivity
  have hT₆' : v₂ * T₆ = a₆ := by rw [hT₆]; field_simp
  have hwpos : 0 < ρ * g := mul_pos hρpos hgpos
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + a₁ + T₂ + T₃ + T₄ + 2 * (ρ * g) + T₆ :=
    ⟨_, rfl⟩
  refine ⟨g, ρ * g, X, hgpos, hwpos, by linarith, by linarith, ?_, ?_, ?_,
    by linarith, ?_, ?_, by linarith, ?_⟩
  · nlinarith [mul_nonneg hm₁.le (show 0 ≤ X - T₂ by linarith)]
  · nlinarith [mul_nonneg hm₂.le (show 0 ≤ X - T₃ by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ X - T₄ by linarith) hE.le]
  · nlinarith [mul_pos hv₂ (show 0 < X - T₆ by linarith)]
  · have h1 : 16 * k₃ * E * (ρ * g) ^ 2 = g * c₁ * g := by rw [hc₁]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hg1 hgpos.le
  · have h1 : v₂ * (ρ * g) = 8 * M * g := by rw [← mul_assoc, hρv]
    linarith

/-- **The parameter condition is sufficient.**  If all seven rate constants are
positive and `k₁ v₁ < k₋₃ (k₋₁ + k₂)`, then for every total enzyme `E > 0` and
every natural number `γ ≥ 2` there are admissible region constants with total
enzyme `E`. -/
theorem exists_admissible {r : Rates} (hv₁ : 0 < r.v₁) (hk₁ : 0 < r.k₁)
    (hkm₁ : 0 < r.km₁) (hk₂ : 0 < r.k₂) (hk₃ : 0 < r.k₃) (hkm₃ : 0 < r.km₃)
    (hv₂ : 0 < r.v₂) {γ : ℕ} (hγ : 2 ≤ γ) {E : ℝ} (hE : 0 < E)
    (hq : r.k₁ * r.v₁ < r.km₃ * (r.km₁ + r.k₂)) :
    ∃ R : Region, R.E = E ∧ Admissible r γ R := by
  have hκ : 0 < r.km₁ + r.k₂ := add_pos hkm₁ hk₂
  have hD : 0 < r.km₃ * (r.km₁ + r.k₂) - r.k₁ * r.v₁ := sub_pos.mpr hq
  have hden : 0 < 2 * r.k₁ * (r.km₁ + r.k₂) := by positivity
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (r.km₃ * (r.km₁ + r.k₂) + r.k₁ * r.v₁)
      / (2 * r.k₁ * (r.km₁ + r.k₂)) := ⟨_, rfl⟩
  have hθpos : 0 < θ := by rw [hθ]; positivity
  have hθden : θ * (2 * r.k₁ * (r.km₁ + r.k₂))
      = r.km₃ * (r.km₁ + r.k₂) + r.k₁ * r.v₁ := by
    rw [hθ]; field_simp
  have hm₁ : θ * r.k₁ < r.km₃ := by
    by_contra hcon
    have h1 : r.km₃ ≤ θ * r.k₁ := not_lt.mp hcon
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * (r.km₁ + r.k₂) by positivity)
    nlinarith [h2, hθden, hD]
  have hm₂ : r.v₁ < θ * (r.km₁ + r.k₂) := by
    by_contra hcon
    have h1 : θ * (r.km₁ + r.k₂) ≤ r.v₁ := not_lt.mp hcon
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * r.k₁ by positivity)
    nlinarith [h2, hθden, hD]
  have hγ0 : (0 : ℝ) ≤ γ := Nat.cast_nonneg γ
  have hM : 0 < r.k₂ + γ * r.km₃ :=
    add_pos_of_pos_of_nonneg hk₂ (mul_nonneg hγ0 hkm₃.le)
  obtain ⟨g, w, X, hg, hw, hX, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_region_constants (m₁ := r.km₃ - θ * r.k₁)
      (m₂ := θ * (r.km₁ + r.k₂) - r.v₁) (E := E) (M := r.k₂ + γ * r.km₃)
      (k₃ := r.k₃) (k₁ := r.k₁) (v₁ := r.v₁) (km₁ := r.km₁) (v₂ := r.v₂)
      (a₁ := 2 * θ) (a₂ := θ * (r.km₃ + (r.km₁ + r.k₂)))
      (a₆ := 2 * (r.v₁ + r.km₁ * E))
      (sub_pos.mpr hm₁) (sub_pos.mpr hm₂) hE hM hk₃ hk₁ hv₁ hkm₁ hv₂
      (by positivity) (by positivity) (by positivity)
  exact ⟨⟨E, θ, g, w, X⟩, rfl,
    ⟨hv₁, hk₁, hkm₁, hk₂, hk₃, hkm₃, hv₂, hγ, hE, hθpos, hg, hw, hX, hm₁, hm₂,
      h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-! ## Solutions -/

/-- The five equations for general rate constants on a set `S` of times.
On `S = [0, ∞)` this is `IsForwardSolution` (`gSol_iff_isForwardSolution`). -/
structure GSol (r : Rates) (γ : ℕ) (S : Set ℝ) (x y b c e : ℝ → ℝ) : Prop where
  dx : ∀ s ∈ S, HasDerivWithinAt x (gX r (x s) (b s) (c s)) S s
  dy : ∀ s ∈ S, HasDerivWithinAt y (gY r γ (y s) (b s) (c s) (e s)) S s
  db : ∀ s ∈ S, HasDerivWithinAt b (gB r γ (x s) (y s) (b s) (c s) (e s)) S s
  dc : ∀ s ∈ S, HasDerivWithinAt c (gC r (x s) (b s) (c s)) S s
  de : ∀ s ∈ S, HasDerivWithinAt e (gE r γ (y s) (b s) (e s)) S s

theorem gSol_iff_isForwardSolution {r : Rates} {γ : ℕ} {x y b c e : ℝ → ℝ} :
    GSol r γ (Ici 0) x y b c e ↔ IsForwardSolution r γ x y b c e :=
  ⟨fun h ↦ ⟨fun t ht ↦ h.dx t ht, fun t ht ↦ h.dy t ht, fun t ht ↦ h.db t ht,
      fun t ht ↦ h.dc t ht, fun t ht ↦ h.de t ht⟩,
    fun h ↦ ⟨fun s hs ↦ h.ds₁ s hs, fun s hs ↦ h.ds₂ s hs,
      fun s hs ↦ h.dx₁ s hs, fun s hs ↦ h.dx₂ s hs, fun s hs ↦ h.de s hs⟩⟩

theorem gSol_of_phase {r : Rates} {γ : ℕ} {z : ℝ → Phase} {S : Set ℝ}
    (hz : ∀ s ∈ S, HasDerivWithinAt z (field r γ (z s)) S s) :
    GSol r γ S (fun u ↦ (z u).1) (fun u ↦ (z u).2.1) (fun u ↦ (z u).2.2.1)
      (fun u ↦ (z u).2.2.2.1) (fun u ↦ (z u).2.2.2.2) :=
  ⟨fun s hs ↦ (hasDerivWithinAt_coords (hz s hs)).1,
    fun s hs ↦ (hasDerivWithinAt_coords (hz s hs)).2.1,
    fun s hs ↦ (hasDerivWithinAt_coords (hz s hs)).2.2.1,
    fun s hs ↦ (hasDerivWithinAt_coords (hz s hs)).2.2.2.1,
    fun s hs ↦ (hasDerivWithinAt_coords (hz s hs)).2.2.2.2⟩

namespace GSol

variable {r : Rates} {γ : ℕ} {S : Set ℝ} {x y b c e : ℝ → ℝ}

theorem hasDerivWithinAt_phase (h : GSol r γ S x y b c e) {s : ℝ} (hs : s ∈ S) :
    HasDerivWithinAt (fun u ↦ ((x u, y u, b u, c u, e u) : Phase))
      (field r γ (x s, y s, b s, c s, e s)) S s :=
  (h.dx s hs).prodMk ((h.dy s hs).prodMk ((h.db s hs).prodMk
    ((h.dc s hs).prodMk (h.de s hs))))

/-- The derivative of the first barrier function along a solution. -/
theorem hasDeriv_L1 (h : GSol r γ S x y b c e) (R : Region) {s : ℝ}
    (hs : s ∈ S) :
    HasDerivWithinAt (fun u ↦ L1 R (x u) (b u) (c u))
      (L1dot r γ R (x s) (y s) (b s) (c s) (e s)) S s := by
  have hx := h.dx s hs
  have hb := h.db s hs
  have hc := h.dc s hs
  have h1 := (hx.fun_mul (hb.fun_add hc)).fun_sub (hb.const_mul R.θ)
  refine h1.congr_deriv ?_
  unfold L1dot
  ring

/-- The derivative of the second barrier function along a solution. -/
theorem hasDeriv_L2 (h : GSol r γ S x y b c e) {s : ℝ} (hs : s ∈ S) :
    HasDerivWithinAt (fun u ↦ L2 (x u) (y u))
      (L2dot r γ (x s) (y s) (b s) (c s) (e s)) S s := by
  have h1 := (h.dx s hs).fun_mul (h.dy s hs)
  refine h1.congr_deriv ?_
  unfold L2dot
  ring

end GSol

/-! ## The trapping region -/

/-- The admissible initial conditions; also the trapping region. -/
structure InitialDataG (R : Region) (x y b c e : ℝ) : Prop where
  hx : R.X < x
  hy : 0 < y
  hb : 0 < b
  hc : 0 < c
  hcons : e + b + c = R.E
  hL1 : L1 R x b c ≤ R.g
  hL2 : L2 x y ≤ R.w

/-- What is known at time `t` about a trajectory that started at
`(x₀, ·, ·, c₀, ·)` in the trapping region. -/
structure TightG (r : Rates) (R : Region) (x₀ c₀ t x y b c e : ℝ) : Prop where
  hlow : x₀ + r.v₁ / 2 * t ≤ x
  hxc : x + c ≤ x₀ + c₀ + r.v₁ * t
  hy : 0 < y
  hb : 0 < b
  hc : 0 < c
  hcons : e + b + c = R.E
  hL1 : L1 R x b c ≤ R.g
  hL2 : L2 x y ≤ R.w

/-- **A priori estimate.**  For admissible constants and `t ≥ 0`: a solution
on `[0, t]` that starts in the trapping region and satisfies the bounds of the
auxiliary outer region on `[0, t]` (including `x ≤ M`) is, at time `t`, again
in the trapping region. -/
theorem prefix_tightG {r : Rates} {γ : ℕ} {R : Region} (A : Admissible r γ R)
    {x y b c e : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hsol : GSol r γ (Icc 0 t) x y b c e)
    (h₀ : InitialDataG R (x 0) (y 0) (b 0) (c 0) (e 0))
    (hK : ∀ s ∈ Icc (0 : ℝ) t, R.X ≤ x s ∧ x s ≤ M ∧ 0 ≤ y s ∧ 0 ≤ b s ∧
      0 ≤ c s ∧ L1 R (x s) (b s) (c s) ≤ 2 * R.g ∧ L2 (x s) (y s) ≤ 2 * R.w) :
    TightG r R (x 0) (c 0) t (x t) (y t) (b t) (c t) (e t) := by
  have hend : t ∈ Icc (0 : ℝ) t := right_mem_Icc.mpr ht
  have hconsAll : ∀ s ∈ Icc (0 : ℝ) t, e s + b s + c s = R.E := by
    intro s hs
    have h := eq_initial_of_deriv_eq_zero_on_Icc
      (f := fun u ↦ e u + b u + c u)
      (f' := fun u ↦ gE r γ (y u) (b u) (e u)
        + gB r γ (x u) (y u) (b u) (c u) (e u) + gC r (x u) (b u) (c u))
      (fun u hu ↦ ((hsol.de u hu).fun_add (hsol.db u hu)).fun_add (hsol.dc u hu))
      (fun u _ ↦ gE_add_gB_add_gC _ _ _ _ _ _ _) s hs
    exact (show e s + b s + c s = e 0 + b 0 + c 0 from h).trans h₀.hcons
  have hO : ∀ s ∈ Icc (0 : ℝ) t, OuterG R (x s) (y s) (b s) (c s) (e s) := by
    intro s hs
    obtain ⟨h1, _, h3, h4, h5, h6, h7⟩ := hK s hs
    exact ⟨h1, h3, h4, h5, hconsAll s hs, h6, h7⟩
  have hlow : x 0 + r.v₁ / 2 * t ≤ x t := by
    have hg : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivWithinAt (fun u : ℝ ↦ x 0 + r.v₁ / 2 * u) (0 + r.v₁ / 2 * 1)
          (Icc (0 : ℝ) t) s := by
      intro s _
      exact ((hasDerivAt_const s (x 0)).fun_add
        ((hasDerivAt_id' s).const_mul (r.v₁ / 2))).hasDerivWithinAt
    have h := le_of_deriv_le_on_Icc
      (f := fun u : ℝ ↦ x 0 + r.v₁ / 2 * u) (f' := fun _ ↦ 0 + r.v₁ / 2 * 1)
      (g := x) (g' := fun u ↦ gX r (x u) (b u) (c u))
      hg hsol.dx (by simp)
      (fun u hu ↦ by
        show 0 + r.v₁ / 2 * 1 ≤ gX r (x u) (b u) (c u)
        linarith [(hO u hu).gX_lower A]) t hend
    exact h
  have hxc : x t + c t ≤ x 0 + c 0 + r.v₁ * t := by
    have hg : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivWithinAt (fun u : ℝ ↦ x 0 + c 0 + r.v₁ * u) (0 + r.v₁ * 1)
          (Icc (0 : ℝ) t) s := by
      intro s _
      exact ((hasDerivAt_const s (x 0 + c 0)).fun_add
        ((hasDerivAt_id' s).const_mul r.v₁)).hasDerivWithinAt
    have h := le_of_deriv_le_on_Icc
      (f := fun u ↦ x u + c u)
      (f' := fun u ↦ gX r (x u) (b u) (c u) + gC r (x u) (b u) (c u))
      (g := fun u : ℝ ↦ x 0 + c 0 + r.v₁ * u) (g' := fun _ ↦ 0 + r.v₁ * 1)
      (fun u hu ↦ (hsol.dx u hu).fun_add (hsol.dc u hu)) hg (by simp)
      (fun u hu ↦ by
        show gX r (x u) (b u) (c u) + gC r (x u) (b u) (c u) ≤ 0 + r.v₁ * 1
        rw [gX_add_gC]
        have := mul_nonneg A.k₂_pos.le (hO u hu).hc
        linarith) t hend
    exact h
  have hy : 0 < y t :=
    pos_of_deriv_ge_neg_mul_on_Icc (M := γ * r.k₃ * R.E + r.v₂) ht hsol.dy
      (fun s hs ↦ (hO s hs).gY_ge A) h₀.hy
  have hb : 0 < b t :=
    pos_of_deriv_ge_neg_mul_on_Icc (M := r.k₁ * M + r.km₃) ht hsol.db
      (fun s hs ↦ by
        have h1 := (hO s hs).gB_ge A
        have h2 : 0 ≤ r.k₁ * (M - x s) * b s :=
          mul_nonneg (mul_nonneg A.k₁_pos.le (by linarith [(hK s hs).2.1]))
            (hO s hs).hb
        nlinarith [h1, h2]) h₀.hb
  have hc : 0 < c t :=
    pos_of_deriv_ge_neg_mul_on_Icc (M := r.km₁ + r.k₂) ht hsol.dc
      (fun s hs ↦ (hO s hs).gC_ge A) h₀.hc
  have hL1 : L1 R (x t) (b t) (c t) ≤ R.g := by
    have h := upper_bound_of_hasDerivWithinAt_neg_above_on_Icc
      (fun u ↦ L1 R (x u) (b u) (c u))
      (fun u ↦ L1dot r γ R (x u) (y u) (b u) (c u) (e u)) R.g 0 t ht
      (fun s hs ↦ hsol.hasDeriv_L1 R hs)
      (fun s hs h1 ↦ (hO s hs).L1dot_neg A h1)
    exact h.trans (max_le h₀.hL1 le_rfl)
  have hL2 : L2 (x t) (y t) ≤ R.w := by
    have h := upper_bound_of_hasDerivWithinAt_neg_above_on_Icc
      (fun u ↦ L2 (x u) (y u))
      (fun u ↦ L2dot r γ (x u) (y u) (b u) (c u) (e u)) R.w 0 t ht
      (fun s hs ↦ hsol.hasDeriv_L2 hs)
      (fun s hs h1 ↦ (hO s hs).L2dot_neg A h1)
    exact h.trans (max_le h₀.hL2 le_rfl)
  exact ⟨hlow, hxc, hy, hb, hc, hconsAll t hend, hL1, hL2⟩

/-! ## Existence on every finite horizon -/

/-- The auxiliary region used for the continuation argument.  It is closed
for all `R`, `M` (`isClosed_outerSetG`) and, when `R` is admissible, contained
in the closed ball of radius `M + E + 1` (`outerSetG_subset_closedBall`). -/
def outerSetG (R : Region) (M : ℝ) : Set Phase :=
  {z | R.X ≤ z.1 ∧ z.1 ≤ M ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2.1 ∧ 0 ≤ z.2.2.2.1 ∧
    -1 ≤ z.2.2.2.2 ∧ z.2.2.2.2 ≤ R.E + 1 ∧
    L1 R z.1 z.2.2.1 z.2.2.2.1 ≤ 2 * R.g ∧ L2 z.1 z.2.1 ≤ 2 * R.w}

theorem isClosed_outerSetG (R : Region) (M : ℝ) : IsClosed (outerSetG R M) := by
  unfold outerSetG L1 L2
  simp only [ofPred_and]
  repeat' apply IsClosed.inter
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

theorem outerSetG_subset_closedBall {r : Rates} {γ : ℕ} {R : Region}
    (A : Admissible r γ R) (M : ℝ) :
    outerSetG R M ⊆ closedBall (0 : Phase) (M + R.E + 1) := by
  rintro ⟨x, y, b, c, e⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hbc := A.mass_le h1 h4 h5 h8
  have hy := A.y_le_one h1 h9
  have hX := A.hX
  have hE := A.hE
  rw [mem_closedBall_zero_iff]
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem outerSetG_mem_nhds {R : Region} {M : ℝ} {z : Phase} (h1 : R.X < z.1)
    (h2 : z.1 < M) (h3 : 0 < z.2.1) (h4 : 0 < z.2.2.1) (h5 : 0 < z.2.2.2.1)
    (h6 : -1 < z.2.2.2.2) (h7 : z.2.2.2.2 < R.E + 1)
    (h8 : L1 R z.1 z.2.2.1 z.2.2.2.1 < 2 * R.g) (h9 : L2 z.1 z.2.1 < 2 * R.w) :
    outerSetG R M ∈ 𝓝 z := by
  have hopen : IsOpen {v : Phase | R.X < v.1 ∧ v.1 < M ∧ 0 < v.2.1 ∧
      0 < v.2.2.1 ∧ 0 < v.2.2.2.1 ∧ -1 < v.2.2.2.2 ∧ v.2.2.2.2 < R.E + 1 ∧
      L1 R v.1 v.2.2.1 v.2.2.2.1 < 2 * R.g ∧ L2 v.1 v.2.1 < 2 * R.w} := by
    unfold L1 L2
    simp only [ofPred_and]
    repeat' apply IsOpen.inter
    all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
  refine mem_of_superset (hopen.mem_nhds ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩) ?_
  rintro v ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  exact ⟨a1.le, a2.le, a3.le, a4.le, a5.le, a6.le, a7.le, a8.le, a9.le⟩

/-- For admissible constants and `t ≥ 0`: a phase-space solution on `[0, t]`
that starts in the trapping region and stays in the auxiliary region
`outerSetG R M` is in the trapping region at time `t`. -/
theorem tight_of_phaseG {r : Rates} {γ : ℕ} {R : Region} (A : Admissible r γ R)
    {x₀ y₀ b₀ c₀ e₀ : ℝ} (h₀ : InitialDataG R x₀ y₀ b₀ c₀ e₀) {z : ℝ → Phase}
    {t M : ℝ} (ht : 0 ≤ t) (hz₀ : z 0 = (x₀, y₀, b₀, c₀, e₀))
    (hz : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt z (field r γ (z s)) (Icc (0 : ℝ) t) s)
    (hK : ∀ s ∈ Icc (0 : ℝ) t, z s ∈ outerSetG R M) :
    TightG r R x₀ c₀ t (z t).1 (z t).2.1 (z t).2.2.1 (z t).2.2.2.1
      (z t).2.2.2.2 := by
  have h := prefix_tightG (M := M) A ht (gSol_of_phase hz)
    (by rw [hz₀]; exact h₀)
    (fun s hs ↦ by
      obtain ⟨a1, a2, a3, a4, a5, _, _, a8, a9⟩ := hK s hs
      exact ⟨a1, a2, a3, a4, a5, a8, a9⟩)
  rw [hz₀] at h
  exact h

theorem exists_solution_IccG {r : Rates} {γ : ℕ} {R : Region}
    (A : Admissible r γ R) {x₀ y₀ b₀ c₀ e₀ : ℝ}
    (h₀ : InitialDataG R x₀ y₀ b₀ c₀ e₀) {T : ℝ} (hT : 0 ≤ T) :
    ∃ z : ℝ → Phase, z 0 = (x₀, y₀, b₀, c₀, e₀) ∧
      (∀ s ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt z (field r γ (z s)) (Icc (0 : ℝ) T) s) ∧
      ∀ s ∈ Icc (0 : ℝ) T, z s ∈ outerSetG R (x₀ + c₀ + r.v₁ * T + 1) := by
  have hX := A.hX
  have hE := A.hE
  have hg := A.hg
  have hw := A.hw
  have hx₀ := h₀.hx
  have hb₀ := h₀.hb
  have hc₀ := h₀.hc
  have hcons₀ := h₀.hcons
  have hvT : 0 ≤ r.v₁ * T := mul_nonneg A.v₁_pos.le hT
  have hmass₀ : b₀ + c₀ ≤ R.E :=
    A.mass_le hx₀.le hb₀.le hc₀.le (by linarith [h₀.hL1])
  have hR : 0 < x₀ + c₀ + r.v₁ * T + 1 + R.E + 1 := by linarith
  refine exists_solution_Icc_of_trap (field_contDiff r γ)
    (isClosed_outerSetG R _) hR (outerSetG_subset_closedBall A _) ?_ hT ?_
  · show R.X ≤ x₀ ∧ x₀ ≤ x₀ + c₀ + r.v₁ * T + 1 ∧ 0 ≤ y₀ ∧ 0 ≤ b₀ ∧ 0 ≤ c₀ ∧
      -1 ≤ e₀ ∧ e₀ ≤ R.E + 1 ∧ L1 R x₀ b₀ c₀ ≤ 2 * R.g ∧ L2 x₀ y₀ ≤ 2 * R.w
    refine ⟨hx₀.le, by linarith, h₀.hy.le, hb₀.le, hc₀.le, by linarith,
      by linarith, by linarith [h₀.hL1], by linarith [h₀.hL2]⟩
  · intro z hz₀ t ht hz hK
    have h := tight_of_phaseG A h₀ ht.1 hz₀ hz hK
    have h1 := h.hlow
    have h2 := h.hxc
    have h3 := h.hcons
    have h4 := h.hb
    have h5 := h.hc
    have h6 : r.v₁ * t ≤ r.v₁ * T := mul_le_mul_of_nonneg_left ht.2 A.v₁_pos.le
    have h7 : 0 ≤ r.v₁ / 2 * t := mul_nonneg (half_pos A.v₁_pos).le ht.1
    have hXz : R.X ≤ (z t).1 := by linarith
    have hmass : (z t).2.2.1 + (z t).2.2.2.1 ≤ R.E :=
      A.mass_le hXz h4.le h5.le (by linarith [h.hL1])
    exact outerSetG_mem_nhds (by linarith) (by linarith) h.hy h.hb h.hc
      (by linarith) (by linarith) (by linarith [h.hL1]) (by linarith [h.hL2])

/-! ## Global existence and invariance of the trapping region -/

theorem exists_globalG {r : Rates} {γ : ℕ} {R : Region} (A : Admissible r γ R)
    {x₀ y₀ b₀ c₀ e₀ : ℝ} (h₀ : InitialDataG R x₀ y₀ b₀ c₀ e₀) :
    ∃ z : ℝ → Phase, z 0 = (x₀, y₀, b₀, c₀, e₀) ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt z (field r γ (z t)) (Ici (0 : ℝ)) t) ∧
      ∀ t, 0 ≤ t →
        TightG r R x₀ c₀ t (z t).1 (z t).2.1 (z t).2.2.1 (z t).2.2.2.1
          (z t).2.2.2.2 := by
  obtain ⟨Z, hZ₀, hZ⟩ := exists_solution_Ici_of_forall_Icc
    (field_contDiff r γ) (x₀, y₀, b₀, c₀, e₀) (fun T hT ↦ by
      obtain ⟨z, hz₀, hz, _⟩ := exists_solution_IccG A h₀ hT
      exact ⟨z, hz₀, hz⟩)
  refine ⟨Z, hZ₀, hZ, ?_⟩
  intro t ht
  obtain ⟨v, hv₀, hv, hvK⟩ := exists_solution_IccG A h₀ ht
  have heq : EqOn Z v (Icc (0 : ℝ) t) :=
    eqOn_Icc_of_contDiff_one (field_contDiff r γ) (by rw [hZ₀, hv₀])
      (fun s hs ↦ (hZ s hs.1).mono Icc_subset_Ici_self) hv
  rw [heq (right_mem_Icc.mpr ht)]
  exact tight_of_phaseG A h₀ ht hv₀ hv hvK

/-- **Invariance.**  For admissible constants, every solution on `[0, ∞)` that
starts in the trapping region stays in it. -/
theorem GSol.tight {r : Rates} {γ : ℕ} {R : Region} (A : Admissible r γ R)
    {x y b c e : ℝ → ℝ} (hsol : GSol r γ (Ici 0) x y b c e)
    (h₀ : InitialDataG R (x 0) (y 0) (b 0) (c 0) (e 0)) {t : ℝ} (ht : 0 ≤ t) :
    TightG r R (x 0) (c 0) t (x t) (y t) (b t) (c t) (e t) := by
  obtain ⟨Z, hZ₀, hZ, hZt⟩ := exists_globalG A h₀
  have heq := eqOn_Ici_of_contDiff_one (field_contDiff r γ)
    (y := Z) (z := fun u ↦ ((x u, y u, b u, c u, e u) : Phase))
    hZ₀ hZ (fun u hu ↦ hsol.hasDerivWithinAt_phase hu) (mem_Ici.mpr ht)
  have h := hZt t ht
  rw [heq] at h
  exact h

/-! ## Asymptotics -/

/-- The conclusions of the general runaway theorem for one trajectory. -/
structure RunsAwayG (r : Rates) (R : Region) (x y b c e : ℝ → ℝ) : Prop where
  /-- At every `t ≥ 0` the concentrations `y, b, c, e` are positive, `x > X`,
  and the trajectory is in the trapping region. -/
  region : ∀ t, 0 ≤ t → 0 < y t ∧ 0 < b t ∧ 0 < c t ∧ 0 < e t ∧
    e t + b t + c t = R.E ∧ R.X < x t ∧
    x t * (b t + c t) - R.θ * b t ≤ R.g ∧ x t * y t ≤ R.w
  /-- For every `t ≥ 0`: `x(t) ≥ x(0) + v₁ t / 2` and
  `x(t) + c(t) ≤ x(0) + c(0) + v₁ t`. -/
  bounds : ∀ t, 0 ≤ t → x 0 + r.v₁ / 2 * t ≤ x t ∧
    x t + c t ≤ x 0 + c 0 + r.v₁ * t
  x_atTop : Tendsto x atTop atTop
  y_zero : Tendsto y atTop (𝓝 0)
  b_zero : Tendsto b atTop (𝓝 0)
  c_zero : Tendsto c atTop (𝓝 0)
  e_total : Tendsto e atTop (𝓝 R.E)

theorem GSol.runsAway {r : Rates} {γ : ℕ} {R : Region} (A : Admissible r γ R)
    {x y b c e : ℝ → ℝ} (hsol : GSol r γ (Ici 0) x y b c e)
    (h₀ : InitialDataG R (x 0) (y 0) (b 0) (c 0) (e 0)) :
    RunsAwayG r R x y b c e := by
  have hT : ∀ t, 0 ≤ t →
      TightG r R (x 0) (c 0) t (x t) (y t) (b t) (c t) (e t) :=
    fun t ht ↦ hsol.tight A h₀ ht
  have hxX : ∀ t, 0 ≤ t → R.X < x t := by
    intro t ht
    have h1 := (hT t ht).hlow
    have h2 : 0 ≤ r.v₁ / 2 * t := mul_nonneg (half_pos A.v₁_pos).le ht
    linarith [h₀.hx]
  have hxpos : ∀ t, 0 ≤ t → 0 < x t := fun t ht ↦ lt_trans A.hX (hxX t ht)
  have hmassx : ∀ t, 0 ≤ t → x t * (b t + c t) ≤ 2 * R.g := fun t ht ↦
    A.x_mul_mass_le (hxX t ht).le (hT t ht).hb.le (hT t ht).hc.le (hT t ht).hL1
  have hxTop : Tendsto x atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left atTop (x 0)
        (tendsto_id.const_mul_atTop (half_pos A.v₁_pos)))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hT t ht).hlow
  have hinvw : Tendsto (fun t ↦ R.w / x t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hxTop
  have hinvg : Tendsto (fun t ↦ 2 * R.g / x t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hxTop
  have hyb : ∀ t, 0 ≤ t → y t ≤ R.w / x t := by
    intro t ht
    rw [le_div_iff₀ (hxpos t ht)]
    have h1 := (hT t ht).hL2
    unfold L2 at h1
    linarith
  have hmb : ∀ t, 0 ≤ t → b t + c t ≤ 2 * R.g / x t := by
    intro t ht
    rw [le_div_iff₀ (hxpos t ht)]
    linarith [hmassx t ht]
  have hy0 : Tendsto y atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinvw ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hT t ht).hy.le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hyb t ht
  have hb0 : Tendsto b atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinvg ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hT t ht).hb.le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      linarith [hmb t ht, (hT t ht).hc]
  have hc0 : Tendsto c atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinvg ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hT t ht).hc.le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      linarith [hmb t ht, (hT t ht).hb]
  have heE : Tendsto e atTop (𝓝 R.E) := by
    have h1 : Tendsto (fun t ↦ R.E - b t - c t) atTop (𝓝 (R.E - 0 - 0)) :=
      (tendsto_const_nhds.sub hb0).sub hc0
    rw [sub_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linarith [(hT t ht).hcons]
  refine ⟨?_, fun t ht ↦ ⟨(hT t ht).hlow, (hT t ht).hxc⟩, hxTop, hy0, hb0, hc0,
    heE⟩
  intro t ht
  have h := hT t ht
  have hx := hxpos t ht
  have hm := hmassx t ht
  have hepos : 0 < e t := by
    have h1 : R.X * R.E ≤ x t * R.E :=
      mul_le_mul_of_nonneg_right (hxX t ht).le A.hE.le
    have h2 : x t * (b t + c t) < x t * R.E := by linarith [A.hX₄, A.hg]
    have h3 : b t + c t < R.E := lt_of_mul_lt_mul_left h2 hx.le
    linarith [h.hcons]
  exact ⟨h.hy, h.hb, h.hc, hepos, h.hcons, hxX t ht, h.hL1, h.hL2⟩

/-- For admissible constants the trapping region is not empty. -/
theorem exists_initialDataG {r : Rates} {γ : ℕ} {R : Region}
    (A : Admissible r γ R) :
    ∃ x₀ y₀ b₀ c₀ e₀ : ℝ, InitialDataG R x₀ y₀ b₀ c₀ e₀ := by
  have hX := A.hX
  have hg := A.hg
  have hw := A.hw
  have hθ := A.hθ
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = R.g / (2 * (R.X + 1)) := ⟨_, rfl⟩
  have hβpos : 0 < β := by rw [hβ]; positivity
  have hβ' : 2 * (R.X + 1) * β = R.g := by rw [hβ]; field_simp
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = R.w / (R.X + 1) := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; positivity
  have hη' : (R.X + 1) * η = R.w := by rw [hη]; field_simp
  refine ⟨R.X + 1, η, β, β, R.E - β - β, by linarith, hηpos, hβpos, hβpos,
    by ring, ?_, ?_⟩
  · unfold L1
    nlinarith [mul_pos hθ hβpos]
  · unfold L2
    linarith

/-! ## Headline statements -/

/-- **Runaway for admissible region constants.**  Let the region constants `R`
be admissible for the rates `r` and the cooperativity `γ`.  Every initial
condition in the trapping region of `R` has a solution on `[0, ∞)`; it has the properties
collected in `RunsAwayG`; and it is the only solution with these initial
values. -/
theorem selkov_runaway_of_admissible {r : Rates} {γ : ℕ} {R : Region}
    (A : Admissible r γ R) {x₀ y₀ b₀ c₀ e₀ : ℝ}
    (h₀ : InitialDataG R x₀ y₀ b₀ c₀ e₀) :
    ∃ s₁ s₂ x₁ x₂ e : ℝ → ℝ,
      (s₁ 0 = x₀ ∧ s₂ 0 = y₀ ∧ x₁ 0 = b₀ ∧ x₂ 0 = c₀ ∧ e 0 = e₀) ∧
      IsForwardSolution r γ s₁ s₂ x₁ x₂ e ∧
      RunsAwayG r R s₁ s₂ x₁ x₂ e ∧
      ∀ s₁' s₂' x₁' x₂' e' : ℝ → ℝ,
        (s₁' 0 = x₀ ∧ s₂' 0 = y₀ ∧ x₁' 0 = b₀ ∧ x₂' 0 = c₀ ∧ e' 0 = e₀) →
        IsForwardSolution r γ s₁' s₂' x₁' x₂' e' →
        ∀ t, 0 ≤ t → s₁' t = s₁ t ∧ s₂' t = s₂ t ∧ x₁' t = x₁ t ∧
          x₂' t = x₂ t ∧ e' t = e t := by
  obtain ⟨Z, hZ₀, hZ, _⟩ := exists_globalG A h₀
  have hsol := gSol_of_phase hZ
  have hfwd := gSol_iff_isForwardSolution.mp hsol
  have hZ1 : (Z 0).1 = x₀ := by rw [hZ₀]
  have hZ2 : (Z 0).2.1 = y₀ := by rw [hZ₀]
  have hZ3 : (Z 0).2.2.1 = b₀ := by rw [hZ₀]
  have hZ4 : (Z 0).2.2.2.1 = c₀ := by rw [hZ₀]
  have hZ5 : (Z 0).2.2.2.2 = e₀ := by rw [hZ₀]
  refine ⟨fun u ↦ (Z u).1, fun u ↦ (Z u).2.1, fun u ↦ (Z u).2.2.1,
    fun u ↦ (Z u).2.2.2.1, fun u ↦ (Z u).2.2.2.2,
    ⟨hZ1, hZ2, hZ3, hZ4, hZ5⟩, hfwd, ?_, ?_⟩
  · apply hsol.runsAway A
    show InitialDataG R (Z 0).1 (Z 0).2.1 (Z 0).2.2.1 (Z 0).2.2.2.1 (Z 0).2.2.2.2
    rw [hZ₀]
    exact h₀
  · intro s₁' s₂' x₁' x₂' e' hinit hsol' t ht
    exact hsol'.unique hfwd (hinit.1.trans hZ1.symm) (hinit.2.1.trans hZ2.symm)
      (hinit.2.2.1.trans hZ3.symm) (hinit.2.2.2.1.trans hZ4.symm)
      (hinit.2.2.2.2.trans hZ5.symm) ht

/-- **Runaway in the five-variable Selkov model for general rate constants.**

Let all seven rate constants be positive, let `γ ≥ 2` be a natural number and
`E > 0` the total enzyme, and suppose `k₁ v₁ < k₋₃ (k₋₁ + k₂)`.  Then there
are positive constants `θ, g, w, X` such that for all initial values with
`s₁(0) > X`, `s₂(0), x₁(0), x₂(0) > 0`, `e(0) + x₁(0) + x₂(0) = E`,
`s₁ (x₁ + x₂) - θ x₁ ≤ g` and `s₁ s₂ ≤ w` at time `0`, the system (1)–(5) has
a solution on `[0, ∞)` which

* stays positive, keeps the enzyme total `E`, and keeps the three
  inequalities;
* satisfies `s₁(0) + v₁ t / 2 ≤ s₁(t)` and
  `s₁(t) + x₂(t) ≤ s₁(0) + x₂(0) + v₁ t`, so that `s₁ → ∞`;
* has `s₂, x₁, x₂ → 0` and `e → E`;
* is the only solution with these initial values. -/
theorem selkov_runaway_general (r : Rates) (hv₁ : 0 < r.v₁) (hk₁ : 0 < r.k₁)
    (hkm₁ : 0 < r.km₁) (hk₂ : 0 < r.k₂) (hk₃ : 0 < r.k₃) (hkm₃ : 0 < r.km₃)
    (hv₂ : 0 < r.v₂) (γ : ℕ) (hγ : 2 ≤ γ) (E : ℝ) (hE : 0 < E)
    (hq : r.k₁ * r.v₁ < r.km₃ * (r.km₁ + r.k₂)) :
    ∃ θ g w X : ℝ, 0 < θ ∧ 0 < g ∧ 0 < w ∧ 0 < X ∧
      ∀ x₀ y₀ b₀ c₀ e₀ : ℝ, X < x₀ → 0 < y₀ → 0 < b₀ → 0 < c₀ →
        e₀ + b₀ + c₀ = E → x₀ * (b₀ + c₀) - θ * b₀ ≤ g → x₀ * y₀ ≤ w →
        ∃ s₁ s₂ x₁ x₂ e : ℝ → ℝ,
          (s₁ 0 = x₀ ∧ s₂ 0 = y₀ ∧ x₁ 0 = b₀ ∧ x₂ 0 = c₀ ∧ e 0 = e₀) ∧
          IsForwardSolution r γ s₁ s₂ x₁ x₂ e ∧
          (∀ t, 0 ≤ t → 0 < s₂ t ∧ 0 < x₁ t ∧ 0 < x₂ t ∧ 0 < e t ∧
            e t + x₁ t + x₂ t = E ∧ X < s₁ t ∧
            s₁ t * (x₁ t + x₂ t) - θ * x₁ t ≤ g ∧ s₁ t * s₂ t ≤ w) ∧
          (∀ t, 0 ≤ t → x₀ + r.v₁ / 2 * t ≤ s₁ t ∧
            s₁ t + x₂ t ≤ x₀ + c₀ + r.v₁ * t) ∧
          Tendsto s₁ atTop atTop ∧ Tendsto s₂ atTop (𝓝 0) ∧
          Tendsto x₁ atTop (𝓝 0) ∧ Tendsto x₂ atTop (𝓝 0) ∧
          Tendsto e atTop (𝓝 E) ∧
          ∀ s₁' s₂' x₁' x₂' e' : ℝ → ℝ,
            (s₁' 0 = x₀ ∧ s₂' 0 = y₀ ∧ x₁' 0 = b₀ ∧ x₂' 0 = c₀ ∧ e' 0 = e₀) →
            IsForwardSolution r γ s₁' s₂' x₁' x₂' e' →
            ∀ t, 0 ≤ t → s₁' t = s₁ t ∧ s₂' t = s₂ t ∧ x₁' t = x₁ t ∧
              x₂' t = x₂ t ∧ e' t = e t := by
  obtain ⟨R, hRE, A⟩ := exists_admissible hv₁ hk₁ hkm₁ hk₂ hk₃ hkm₃ hv₂ hγ hE hq
  subst hRE
  refine ⟨R.θ, R.g, R.w, R.X, A.hθ, A.hg, A.hw, A.hX, ?_⟩
  intro x₀ y₀ b₀ c₀ e₀ hx hy hb hc hcons hL1 hL2
  have h₀ : InitialDataG R x₀ y₀ b₀ c₀ e₀ := ⟨hx, hy, hb, hc, hcons, hL1, hL2⟩
  obtain ⟨s₁, s₂, x₁, x₂, e, hinit, hfwd, hrun, huniq⟩ :=
    selkov_runaway_of_admissible A h₀
  refine ⟨s₁, s₂, x₁, x₂, e, hinit, hfwd, hrun.region, ?_, hrun.x_atTop,
    hrun.y_zero, hrun.b_zero, hrun.c_zero, hrun.e_total, huniq⟩
  intro t ht
  have h := hrun.bounds t ht
  rw [hinit.1, hinit.2.2.2.1] at h
  exact h

/-- **The open question, for general rate constants.**  If all rate constants
are positive, `γ ≥ 2` is a natural number, `E > 0` and
`k₁ v₁ < k₋₃ (k₋₁ + k₂)`, then the
five-variable Selkov system has a solution on `[0, ∞)` with positive
concentrations and total enzyme `E` whose substrate concentration tends to
infinity (while the product and both active enzyme forms tend to zero). -/
theorem exists_unbounded_positive_solution (r : Rates) (hv₁ : 0 < r.v₁)
    (hk₁ : 0 < r.k₁) (hkm₁ : 0 < r.km₁) (hk₂ : 0 < r.k₂) (hk₃ : 0 < r.k₃)
    (hkm₃ : 0 < r.km₃) (hv₂ : 0 < r.v₂) (γ : ℕ) (hγ : 2 ≤ γ) (E : ℝ)
    (hE : 0 < E) (hq : r.k₁ * r.v₁ < r.km₃ * (r.km₁ + r.k₂)) :
    ∃ s₁ s₂ x₁ x₂ e : ℝ → ℝ,
      IsForwardSolution r γ s₁ s₂ x₁ x₂ e ∧
      (∀ t, 0 ≤ t → 0 < s₁ t ∧ 0 < s₂ t ∧ 0 < x₁ t ∧ 0 < x₂ t ∧ 0 < e t ∧
        e t + x₁ t + x₂ t = E) ∧
      Tendsto s₁ atTop atTop ∧ Tendsto s₂ atTop (𝓝 0) ∧
      Tendsto x₁ atTop (𝓝 0) ∧ Tendsto x₂ atTop (𝓝 0) ∧
      Tendsto e atTop (𝓝 E) := by
  obtain ⟨R, hRE, A⟩ := exists_admissible hv₁ hk₁ hkm₁ hk₂ hk₃ hkm₃ hv₂ hγ hE hq
  subst hRE
  obtain ⟨x₀, y₀, b₀, c₀, e₀, h₀⟩ := exists_initialDataG A
  obtain ⟨s₁, s₂, x₁, x₂, e, _, hfwd, hrun, _⟩ :=
    selkov_runaway_of_admissible A h₀
  refine ⟨s₁, s₂, x₁, x₂, e, hfwd, ?_, hrun.x_atTop, hrun.y_zero, hrun.b_zero,
    hrun.c_zero, hrun.e_total⟩
  intro t ht
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := hrun.region t ht
  exact ⟨lt_trans A.hX h6, h1, h2, h3, h4, h5⟩

/-! ## Supply larger than the maximal turnover -/

/-- If `k₂ ≥ 0` and the enzyme concentrations `x₁` and `e` of a solution are non-negative,
then `s₁ + x₂` grows at least at the rate `v₁ - k₂ E`, where
`E = e(0) + x₁(0) + x₂(0)` is the total enzyme: for every `t ≥ 0`,
`s₁(0) + x₂(0) + (v₁ - k₂ E) t ≤ s₁(t) + x₂(t)`. -/
theorem IsForwardSolution.supply_lower_bound {r : Rates} {γ : ℕ}
    {s₁ s₂ x₁ x₂ e : ℝ → ℝ} (h : IsForwardSolution r γ s₁ s₂ x₁ x₂ e)
    (hk₂ : 0 ≤ r.k₂) (hnn : ∀ t, 0 ≤ t → 0 ≤ x₁ t ∧ 0 ≤ e t) {t : ℝ}
    (ht : 0 ≤ t) :
    s₁ 0 + x₂ 0 + (r.v₁ - r.k₂ * (e 0 + x₁ 0 + x₂ 0)) * t ≤ s₁ t + x₂ t := by
  have hg : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt
      (fun u : ℝ ↦ s₁ 0 + x₂ 0 + (r.v₁ - r.k₂ * (e 0 + x₁ 0 + x₂ 0)) * u)
      (0 + (r.v₁ - r.k₂ * (e 0 + x₁ 0 + x₂ 0)) * 1) (Icc (0 : ℝ) t) s := by
    intro s _
    exact ((hasDerivAt_const s (s₁ 0 + x₂ 0)).fun_add
      ((hasDerivAt_id' s).const_mul _)).hasDerivWithinAt
  have hf : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun u ↦ s₁ u + x₂ u)
      (r.v₁ - r.k₂ * x₂ s) (Icc (0 : ℝ) t) s := fun s hs ↦
    (h.hasDerivWithinAt_substrate_balance hs.1).mono Icc_subset_Ici_self
  have hle : ∀ s ∈ Icc (0 : ℝ) t,
      0 + (r.v₁ - r.k₂ * (e 0 + x₁ 0 + x₂ 0)) * 1 ≤ r.v₁ - r.k₂ * x₂ s := by
    intro s hs
    have hc := h.enzyme_conserved hs.1
    obtain ⟨h1, h2⟩ := hnn s hs.1
    have h3 : r.k₂ * x₂ s ≤ r.k₂ * (e 0 + x₁ 0 + x₂ 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hk₂
    linarith
  exact le_of_deriv_le_on_Icc hg hf (by simp) hle t (right_mem_Icc.mpr ht)

/-- **Supply larger than the maximal turnover.**  If `k₂ ≥ 0` and `v₁ > k₂ E`, where `E`
is the total enzyme, then the substrate concentration of every solution with
non-negative enzyme concentrations `x₁`, `e` tends to infinity.  This holds
for every natural number `γ`, and no condition on the other rate constants is
used. -/
theorem IsForwardSolution.tendsto_atTop_of_supply_gt {r : Rates} {γ : ℕ}
    {s₁ s₂ x₁ x₂ e : ℝ → ℝ} (h : IsForwardSolution r γ s₁ s₂ x₁ x₂ e)
    (hk₂ : 0 ≤ r.k₂) (hnn : ∀ t, 0 ≤ t → 0 ≤ x₁ t ∧ 0 ≤ e t)
    (hsupply : r.k₂ * (e 0 + x₁ 0 + x₂ 0) < r.v₁) :
    Tendsto s₁ atTop atTop := by
  have hpos : 0 < r.v₁ - r.k₂ * (e 0 + x₁ 0 + x₂ 0) := sub_pos.mpr hsupply
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_left atTop (s₁ 0 + x₂ 0 - (e 0 + x₁ 0 + x₂ 0))
      (tendsto_id.const_mul_atTop hpos))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h1 := h.supply_lower_bound hk₂ hnn ht
  have hc := h.enzyme_conserved ht
  obtain ⟨h2, h3⟩ := hnn t ht
  show s₁ 0 + x₂ 0 - (e 0 + x₁ 0 + x₂ 0)
    + (r.v₁ - r.k₂ * (e 0 + x₁ 0 + x₂ 0)) * t ≤ s₁ t
  linarith

end SelkovRunaway
