module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# The Selkov runaway instance: pointwise inequalities

Pure real arithmetic for the instance `γ = 2`, total enzyme `1`, `v₁ = 1/4`,
all other rate constants `1` of the five-variable Selkov system.  With
`x = s₁`, `y = s₂`, `b = x₁`, `c = x₂` and free enzyme `e`, the right-hand
sides are

* `fX = 1/4 - x b + c`,
* `fY = c - 2 y² e + 2 b - y`,
* `fB = -(x b) + 2 c + y² e - b`,
* `fC = x b - 2 c`,
* `fE = -(y² e) + b`.

The two barrier functions are `G1 = x² (b + c) - x b / 2`, which is
`x² (b + c - b / (2 x))`, and `G2 = x² y`.  This file proves that inside the
auxiliary region `Outer` (`x ≥ 99`, `G1 ≤ 3/2`, `G2 ≤ 5`, nonnegativity and
the conservation law) the derivative of `G1` along the flow is negative
whenever `G1 ≥ 1`, and that of `G2` is negative whenever `G2 ≥ 4`.  No
calculus is used here.
-/

noncomputable section

namespace SelkovRunaway

/-- Right-hand side of the substrate equation. -/
def fX (x b c : ℝ) : ℝ := 1 / 4 - x * b + c

/-- Right-hand side of the product equation. -/
def fY (y b c e : ℝ) : ℝ := c - 2 * y ^ 2 * e + 2 * b - y

/-- Right-hand side of the equation for the activated enzyme `x₁`. -/
def fB (x y b c e : ℝ) : ℝ := -(x * b) + 2 * c + y ^ 2 * e - b

/-- Right-hand side of the equation for the enzyme–substrate complex `x₂`. -/
def fC (x b c : ℝ) : ℝ := x * b - 2 * c

/-- Right-hand side of the equation for the inactive enzyme `e`. -/
def fE (y b e : ℝ) : ℝ := -(y ^ 2 * e) + b

/-- First barrier function, `x² (b + c - b / (2 x))` written without division. -/
def G1 (x b c : ℝ) : ℝ := x ^ 2 * (b + c) - x * b / 2

/-- Second barrier function. -/
def G2 (x y : ℝ) : ℝ := x ^ 2 * y

/-- Derivative of `G1` along the vector field. -/
def G1dot (x y b c e : ℝ) : ℝ :=
  2 * x * fX x b c * (b + c) + x ^ 2 * (fB x y b c e + fC x b c)
    - (fX x b c * b + x * fB x y b c e) / 2

/-- Derivative of `G2` along the vector field. -/
def G2dot (x y b c e : ℝ) : ℝ :=
  2 * x * fX x b c * y + x ^ 2 * fY y b c e

theorem fE_add_fB_add_fC (x y b c e : ℝ) :
    fE y b e + fB x y b c e + fC x b c = 0 := by
  unfold fE fB fC
  ring

theorem fX_add_fC (x b c : ℝ) : fX x b c + fC x b c = 1 / 4 - c := by
  unfold fX fC
  ring

theorem G1_eq_div {x : ℝ} (hx : x ≠ 0) (b c : ℝ) :
    x ^ 2 * (b + c - b / (2 * x)) = G1 x b c := by
  unfold G1
  field_simp

/-! ### Consequences of the first barrier alone -/

section Mass

variable {x b c : ℝ}

theorem x_mul_mass_le (hx : 99 ≤ x) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hG1 : G1 x b c ≤ 3 / 2) : x * (b + c) ≤ 2 / 100 := by
  unfold G1 at hG1
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hxc : 0 ≤ x * c := mul_nonneg hx0 hc
  have hxa : 0 ≤ x * (b + c) := mul_nonneg hx0 (add_nonneg hb hc)
  have hid : x * (b + c) * (x - 1 / 2) =
      (x ^ 2 * (b + c) - x * b / 2) - x * c / 2 := by ring
  have h1 : x * (b + c) * (x - 1 / 2) ≤ 3 / 2 := by rw [hid]; linarith
  have h2 : 0 ≤ x * (b + c) * (x - 1 / 2 - 197 / 2) :=
    mul_nonneg hxa (by linarith)
  nlinarith

theorem x_sq_mul_mass_le (hx : 99 ≤ x) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hG1 : G1 x b c ≤ 3 / 2) : x ^ 2 * (b + c) ≤ 151 / 100 := by
  have h := x_mul_mass_le hx hb hc hG1
  unfold G1 at hG1
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hxc : 0 ≤ x * c := mul_nonneg hx0 hc
  have hid : x ^ 2 * (b + c) =
      (x ^ 2 * (b + c) - x * b / 2) - x * c / 2 + x * (b + c) / 2 := by ring
  rw [hid]
  linarith

theorem mass_le (hx : 99 ≤ x) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hG1 : G1 x b c ≤ 3 / 2) : b + c ≤ 1 / 1000 := by
  have h := x_mul_mass_le hx hb hc hG1
  have h2 : 0 ≤ (b + c) * (x - 99) :=
    mul_nonneg (add_nonneg hb hc) (by linarith)
  nlinarith

end Mass

/-! ### The auxiliary region -/

/-- The auxiliary (outer) region in which all differential inequalities are
proved.  It is slightly larger than the trapping region of the theorem. -/
structure Outer (x y b c e : ℝ) : Prop where
  hx : 99 ≤ x
  hy : 0 ≤ y
  hb : 0 ≤ b
  hc : 0 ≤ c
  hcons : e + b + c = 1
  hG1 : G1 x b c ≤ 3 / 2
  hG2 : G2 x y ≤ 5

namespace Outer

variable {x y b c e : ℝ}

theorem x_nonneg (h : Outer x y b c e) : 0 ≤ x := by linarith [h.hx]

theorem x_pos (h : Outer x y b c e) : 0 < x := by linarith [h.hx]

theorem x_mul_mass (h : Outer x y b c e) : x * (b + c) ≤ 2 / 100 :=
  x_mul_mass_le h.hx h.hb h.hc h.hG1

theorem x_sq_mul_mass (h : Outer x y b c e) : x ^ 2 * (b + c) ≤ 151 / 100 :=
  x_sq_mul_mass_le h.hx h.hb h.hc h.hG1

theorem mass (h : Outer x y b c e) : b + c ≤ 1 / 1000 :=
  mass_le h.hx h.hb h.hc h.hG1

theorem e_le_one (h : Outer x y b c e) : e ≤ 1 := by
  linarith [h.hcons, h.hb, h.hc]

theorem e_lower (h : Outer x y b c e) : 999 / 1000 ≤ e := by
  linarith [h.hcons, h.mass]

theorem e_nonneg (h : Outer x y b c e) : 0 ≤ e := by linarith [h.e_lower]

/-- In the auxiliary region `Outer` the substrate derivative is at least `0.23`. -/
theorem fX_lower (h : Outer x y b c e) : 23 / 100 ≤ fX x b c := by
  have h1 := h.x_mul_mass
  have hxc : 0 ≤ x * c := mul_nonneg h.x_nonneg h.hc
  unfold fX
  nlinarith [h.hc]

/-- In the auxiliary region `Outer` the substrate derivative is at most `0.251`,
slightly more than the input. -/
theorem fX_upper (h : Outer x y b c e) : fX x b c ≤ 251 / 1000 := by
  have h1 := h.mass
  have hxb : 0 ≤ x * b := mul_nonneg h.x_nonneg h.hb
  unfold fX
  linarith [h.hb]

theorem x_mul_y (h : Outer x y b c e) : x * y ≤ 5 / 99 := by
  have hG2 := h.hG2
  unfold G2 at hG2
  have hxy : 0 ≤ x * y := mul_nonneg h.x_nonneg h.hy
  have h2 : 0 ≤ x * y * (x - 99) := mul_nonneg hxy (by linarith [h.hx])
  nlinarith

theorem y_le (h : Outer x y b c e) : y ≤ 1 / 1000 := by
  have h1 := h.x_mul_y
  have h2 : 0 ≤ y * (x - 99) := mul_nonneg h.hy (by linarith [h.hx])
  nlinarith

/-- On the part of the outer region where `G1 ≥ 1`, the function `G1`
strictly decreases along the flow. -/
theorem G1dot_neg (h : Outer x y b c e) (h1 : 1 ≤ G1 x b c) :
    G1dot x y b c e < 0 := by
  have hx0 := h.x_nonneg
  have hxpos := h.x_pos
  have hFl := h.fX_lower
  have hFu := h.fX_upper
  have he1 := h.e_le_one
  have he0 := h.e_nonneg
  have hid : G1dot x y b c e =
      -(x * (b + c)) * (1 - 2 * fX x b c) + (x * y) ^ 2
        - (fX x b c * b / 2 + (x * y) ^ 2 * (1 - e) + x * y ^ 2 * e / 2
            + b * (x * (x - 3)) / 2) := by
    unfold G1dot fB fC
    ring
  have t1 : 0 ≤ fX x b c * b / 2 := by
    have : 0 ≤ fX x b c * b := mul_nonneg (by linarith) h.hb
    linarith
  have t2 : 0 ≤ (x * y) ^ 2 * (1 - e) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have t3 : 0 ≤ x * y ^ 2 * e / 2 := by
    have : 0 ≤ x * y ^ 2 * e := mul_nonneg (mul_nonneg hx0 (sq_nonneg _)) he0
    linarith
  have t4 : 0 ≤ b * (x * (x - 3)) / 2 := by
    have : 0 ≤ b * (x * (x - 3)) :=
      mul_nonneg h.hb (mul_nonneg hx0 (by linarith [h.hx]))
    linarith
  -- The two competing terms.
  have hA0 : 0 ≤ x * (b + c) := mul_nonneg hx0 (add_nonneg h.hb h.hc)
  have hxb : 0 ≤ x * b := mul_nonneg hx0 h.hb
  have hA1 : 1 ≤ x * (x * (b + c)) := by
    unfold G1 at h1
    have : x * (x * (b + c)) = x ^ 2 * (b + c) := by ring
    rw [this]
    linarith
  have hApos : 0 < x * (b + c) := by
    by_contra hneg
    have hle : x * (b + c) ≤ 0 := not_lt.mp hneg
    have : x * (x * (b + c)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hx0 hle
    linarith
  have hP0 : 0 ≤ x * y := mul_nonneg hx0 h.hy
  have hP99 := h.x_mul_y
  have hxP : x * (x * y) ≤ 5 := by
    have hG2 := h.hG2
    unfold G2 at hG2
    have : x * (x * y) = x ^ 2 * y := by ring
    rw [this]
    exact hG2
  have hPA : x * y ≤ 5 * (x * (b + c)) := by
    have hmul : x * (x * y) ≤ x * (5 * (x * (b + c))) := by nlinarith
    exact le_of_mul_le_mul_left hmul hxpos
  have hPP : (x * y) ^ 2 ≤ 25 / 99 * (x * (b + c)) := by
    have h3 : 0 ≤ x * y * (5 / 99 - x * y) := mul_nonneg hP0 (by linarith)
    nlinarith
  have hAF : 498 / 1000 * (x * (b + c)) ≤
      x * (b + c) * (1 - 2 * fX x b c) := by
    have h3 : 0 ≤ x * (b + c) * (1 - 2 * fX x b c - 498 / 1000) :=
      mul_nonneg hA0 (by linarith)
    nlinarith
  rw [hid]
  nlinarith

/-- On the part of the outer region where `G2 ≥ 4`, the function `G2`
strictly decreases along the flow. -/
theorem G2dot_neg (h : Outer x y b c e) (h4 : 4 ≤ G2 x y) :
    G2dot x y b c e < 0 := by
  have hx0 := h.x_nonneg
  have hFl := h.fX_lower
  have hFu := h.fX_upper
  have he0 := h.e_nonneg
  have hP0 : 0 ≤ x * y := mul_nonneg hx0 h.hy
  have hP99 := h.x_mul_y
  have hM := h.x_sq_mul_mass
  have hid : G2dot x y b c e =
      2 * (fX x b c * (x * y)) + 2 * (x ^ 2 * (b + c)) - G2 x y
        - (x ^ 2 * c + 2 * ((x * y) ^ 2 * e)) := by
    unfold G2dot fY G2
    ring
  have t1 : 0 ≤ x ^ 2 * c := mul_nonneg (sq_nonneg _) h.hc
  have t2 : 0 ≤ (x * y) ^ 2 * e := mul_nonneg (sq_nonneg _) he0
  have hFP : fX x b c * (x * y) ≤ 251 / 1000 * (5 / 99) :=
    mul_le_mul hFu hP99 hP0 (by norm_num)
  rw [hid]
  linarith

/-- Lower bound used for positivity of the product. -/
theorem fY_ge (h : Outer x y b c e) : -(3 * y) ≤ fY y b c e := by
  have hy1 := h.y_le
  have he1 := h.e_le_one
  have he0 := h.e_nonneg
  have hye : y * e ≤ 1 := by
    have : y * e ≤ 1 / 1000 * 1 := mul_le_mul hy1 he1 he0 (by norm_num)
    linarith
  have h2 : 0 ≤ y * (1 - y * e) := mul_nonneg h.hy (by linarith)
  unfold fY
  nlinarith [h.hb, h.hc]

/-- Lower bound used for positivity of `x₁`. -/
theorem fB_ge (h : Outer x y b c e) : -((x + 1) * b) ≤ fB x y b c e := by
  have t : 0 ≤ y ^ 2 * e := mul_nonneg (sq_nonneg _) h.e_nonneg
  unfold fB
  nlinarith [h.hc]

/-- Lower bound used for positivity of `x₂`. -/
theorem fC_ge (h : Outer x y b c e) : -(2 * c) ≤ fC x b c := by
  have t : 0 ≤ x * b := mul_nonneg h.x_nonneg h.hb
  unfold fC
  linarith

/-- The inequality behind the lower bound `x(t) ≥ x₀ + t/4 - const`. -/
theorem mass_flux (h : Outer x y b c e) : c * x ^ 2 ≤ 7 * fX x b c := by
  have h1 := h.x_sq_mul_mass
  have h2 := h.fX_lower
  have t : 0 ≤ x ^ 2 * b := mul_nonneg (sq_nonneg _) h.hb
  nlinarith

end Outer

end SelkovRunaway
