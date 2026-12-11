module

public import SelkovRunaway.Barrier
public import SelkovRunaway.OdeTrappingRegion
public import SelkovRunaway.Algebra
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Runaway solutions of the five-variable Selkov model of glycolysis

The mass-action system of Sel'kov (1968), in the corrected form (1)–(5) of
Brechmann and Rendall, *Unbounded solutions of models for glycolysis*
(J. Math. Biol. 82 (2021)), for substrate `s₁`, product `s₂` and the three
enzyme states `x₁`, `x₂`, `e`:

```
s₁' = v₁ - k₁ s₁ x₁ + k₋₁ x₂
s₂' = k₂ x₂ - γ k₃ s₂^γ e + γ k₋₃ x₁ - v₂ s₂
x₁' = -k₁ s₁ x₁ + (k₋₁ + k₂) x₂ + k₃ s₂^γ e - k₋₃ x₁
x₂' = k₁ s₁ x₁ - (k₋₁ + k₂) x₂
e'  = -k₃ s₂^γ e + k₋₃ x₁
```

`IsForwardSolution` states these five equations on `[0, ∞)` for arbitrary
rate constants and a natural number `γ`.

The main result concerns the instance `γ = 2`, `v₁ = 1/4`, every other rate
constant `1`, total enzyme `1`.  Writing `x, y, b, c, e` for
`s₁, s₂, x₁, x₂, e`: every initial condition with `y, b, c > 0`,
`e + b + c = 1`, `x ≥ 100`, `x² (b + c - b/(2x)) ≤ 1` and `x² y ≤ 4` has a
unique solution on `[0, ∞)`; it stays in that region, the substrate satisfies
`|x(t) - x(0) - t/4| ≤ 1/10` (so it is unbounded), and `y, b, c → 0`,
`e → 1`.  See `selkov_instance_runaway_explicit`.

At the same rate constants the system has a positive steady state
(`instance_steadyState`), so the unbounded solutions coexist with an
equilibrium.
-/

noncomputable section

namespace SelkovRunaway

open Metric Set Filter
open scoped Topology
open SelkovRunaway.Barrier
open SelkovRunaway.OdeFiniteHorizon
open SelkovRunaway.OdeTrappingRegion

/-! ## The model with general rate constants -/

/-- The seven rate constants of the Selkov network.  `km₁` and `km₃` are the
backward constants `k₋₁` and `k₋₃`. -/
structure Rates where
  v₁ : ℝ
  k₁ : ℝ
  km₁ : ℝ
  k₂ : ℝ
  k₃ : ℝ
  km₃ : ℝ
  v₂ : ℝ

/-- The five functions `s₁, s₂, x₁, x₂, e` solve the Selkov system (1)–(5) on
`[0, ∞)`: at every `t ≥ 0` each has the stated derivative within `[0, ∞)`
(a two-sided derivative for `t > 0`, the right derivative at `t = 0`). -/
structure IsForwardSolution (r : Rates) (γ : ℕ) (s₁ s₂ x₁ x₂ e : ℝ → ℝ) :
    Prop where
  ds₁ : ∀ t, 0 ≤ t → HasDerivWithinAt s₁
    (r.v₁ - r.k₁ * s₁ t * x₁ t + r.km₁ * x₂ t) (Ici 0) t
  ds₂ : ∀ t, 0 ≤ t → HasDerivWithinAt s₂
    (r.k₂ * x₂ t - γ * r.k₃ * s₂ t ^ γ * e t + γ * r.km₃ * x₁ t - r.v₂ * s₂ t)
    (Ici 0) t
  dx₁ : ∀ t, 0 ≤ t → HasDerivWithinAt x₁
    (-(r.k₁ * s₁ t * x₁ t) + (r.km₁ + r.k₂) * x₂ t + r.k₃ * s₂ t ^ γ * e t
      - r.km₃ * x₁ t) (Ici 0) t
  dx₂ : ∀ t, 0 ≤ t → HasDerivWithinAt x₂
    (r.k₁ * s₁ t * x₁ t - (r.km₁ + r.k₂) * x₂ t) (Ici 0) t
  de : ∀ t, 0 ≤ t → HasDerivWithinAt e
    (-(r.k₃ * s₂ t ^ γ * e t) + r.km₃ * x₁ t) (Ici 0) t

/-- The phase space `(s₁, s₂, x₁, x₂, e)` with the maximum norm. -/
abbrev Phase := ℝ × ℝ × ℝ × ℝ × ℝ

/-- The right-hand side of (1)–(5) as a vector field on the phase space. -/
def field (r : Rates) (γ : ℕ) (z : Phase) : Phase :=
  (r.v₁ - r.k₁ * z.1 * z.2.2.1 + r.km₁ * z.2.2.2.1,
   r.k₂ * z.2.2.2.1 - γ * r.k₃ * z.2.1 ^ γ * z.2.2.2.2 + γ * r.km₃ * z.2.2.1
     - r.v₂ * z.2.1,
   -(r.k₁ * z.1 * z.2.2.1) + (r.km₁ + r.k₂) * z.2.2.2.1
     + r.k₃ * z.2.1 ^ γ * z.2.2.2.2 - r.km₃ * z.2.2.1,
   r.k₁ * z.1 * z.2.2.1 - (r.km₁ + r.k₂) * z.2.2.2.1,
   -(r.k₃ * z.2.1 ^ γ * z.2.2.2.2) + r.km₃ * z.2.2.1)

theorem field_contDiff (r : Rates) (γ : ℕ) : ContDiff ℝ 1 (field r γ) := by
  unfold field
  fun_prop

/-- Coordinates of a differentiable curve in the phase space. -/
theorem hasDerivWithinAt_coords {z : ℝ → Phase} {v : Phase} {S : Set ℝ}
    {t : ℝ} (h : HasDerivWithinAt z v S t) :
    HasDerivWithinAt (fun u ↦ (z u).1) v.1 S t ∧
    HasDerivWithinAt (fun u ↦ (z u).2.1) v.2.1 S t ∧
    HasDerivWithinAt (fun u ↦ (z u).2.2.1) v.2.2.1 S t ∧
    HasDerivWithinAt (fun u ↦ (z u).2.2.2.1) v.2.2.2.1 S t ∧
    HasDerivWithinAt (fun u ↦ (z u).2.2.2.2) v.2.2.2.2 S t := by
  have hF := h.hasFDerivWithinAt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using hF.fst.hasDerivWithinAt
  · simpa using hF.snd.fst.hasDerivWithinAt
  · simpa using hF.snd.snd.fst.hasDerivWithinAt
  · simpa using hF.snd.snd.snd.fst.hasDerivWithinAt
  · simpa using hF.snd.snd.snd.snd.hasDerivWithinAt

/-- A forward solution, bundled as a curve in the phase space. -/
theorem IsForwardSolution.hasDerivWithinAt_phase {r : Rates} {γ : ℕ}
    {s₁ s₂ x₁ x₂ e : ℝ → ℝ} (h : IsForwardSolution r γ s₁ s₂ x₁ x₂ e)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ ((s₁ u, s₂ u, x₁ u, x₂ u, e u) : Phase))
      (field r γ (s₁ t, s₂ t, x₁ t, x₂ t, e t)) (Ici 0) t :=
  (h.ds₁ t ht).prodMk ((h.ds₂ t ht).prodMk ((h.dx₁ t ht).prodMk
    ((h.dx₂ t ht).prodMk (h.de t ht))))

/-- The coordinates of a phase-space solution form a forward solution. -/
theorem isForwardSolution_of_phase {r : Rates} {γ : ℕ} {z : ℝ → Phase}
    (hz : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt z (field r γ (z t)) (Ici (0 : ℝ)) t) :
    IsForwardSolution r γ (fun u ↦ (z u).1) (fun u ↦ (z u).2.1)
      (fun u ↦ (z u).2.2.1) (fun u ↦ (z u).2.2.2.1) (fun u ↦ (z u).2.2.2.2) :=
  ⟨fun t ht ↦ (hasDerivWithinAt_coords (hz t ht)).1,
   fun t ht ↦ (hasDerivWithinAt_coords (hz t ht)).2.1,
   fun t ht ↦ (hasDerivWithinAt_coords (hz t ht)).2.2.1,
   fun t ht ↦ (hasDerivWithinAt_coords (hz t ht)).2.2.2.1,
   fun t ht ↦ (hasDerivWithinAt_coords (hz t ht)).2.2.2.2⟩

/-- **Uniqueness.**  Two forward solutions of the same system (the same rate
constants and the same `γ`) with the same five initial values agree
on `[0, ∞)`; no positivity is needed. -/
theorem IsForwardSolution.unique {r : Rates} {γ : ℕ}
    {s₁ s₂ x₁ x₂ e s₁' s₂' x₁' x₂' e' : ℝ → ℝ}
    (h : IsForwardSolution r γ s₁ s₂ x₁ x₂ e)
    (h' : IsForwardSolution r γ s₁' s₂' x₁' x₂' e')
    (h₁ : s₁ 0 = s₁' 0) (h₂ : s₂ 0 = s₂' 0) (h₃ : x₁ 0 = x₁' 0)
    (h₄ : x₂ 0 = x₂' 0) (h₅ : e 0 = e' 0) {t : ℝ} (ht : 0 ≤ t) :
    s₁ t = s₁' t ∧ s₂ t = s₂' t ∧ x₁ t = x₁' t ∧ x₂ t = x₂' t ∧ e t = e' t := by
  have heq := eqOn_Ici_of_contDiff_one (field_contDiff r γ)
    (y := fun u ↦ ((s₁ u, s₂ u, x₁ u, x₂ u, e u) : Phase))
    (z := fun u ↦ ((s₁' u, s₂' u, x₁' u, x₂' u, e' u) : Phase))
    (by simp only [h₁, h₂, h₃, h₄, h₅])
    (fun u hu ↦ h.hasDerivWithinAt_phase hu)
    (fun u hu ↦ h'.hasDerivWithinAt_phase hu) (mem_Ici.mpr ht)
  simpa only [Prod.mk.injEq] using heq

/-- **Conservation of enzyme** for arbitrary rate constants. -/
theorem IsForwardSolution.enzyme_conserved {r : Rates} {γ : ℕ}
    {s₁ s₂ x₁ x₂ e : ℝ → ℝ} (h : IsForwardSolution r γ s₁ s₂ x₁ x₂ e)
    {t : ℝ} (ht : 0 ≤ t) : e t + x₁ t + x₂ t = e 0 + x₁ 0 + x₂ 0 := by
  have hd : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun u ↦ e u + x₁ u + x₂ u)
        ((-(r.k₃ * s₂ s ^ γ * e s) + r.km₃ * x₁ s)
          + (-(r.k₁ * s₁ s * x₁ s) + (r.km₁ + r.k₂) * x₂ s
              + r.k₃ * s₂ s ^ γ * e s - r.km₃ * x₁ s)
          + (r.k₁ * s₁ s * x₁ s - (r.km₁ + r.k₂) * x₂ s))
        (Icc (0 : ℝ) t) s := by
    intro s hs
    exact (((h.de s hs.1).fun_add (h.dx₁ s hs.1)).fun_add (h.dx₂ s hs.1)).mono
      Icc_subset_Ici_self
  exact eq_initial_of_deriv_eq_zero_on_Icc hd (fun s _ ↦ by ring) t
    (right_mem_Icc.mpr ht)

/-- **Substrate balance** for arbitrary rate constants: the derivative of
`s₁ + x₂` is the input minus the catalytic throughput, `v₁ - k₂ x₂`. -/
theorem IsForwardSolution.hasDerivWithinAt_substrate_balance {r : Rates}
    {γ : ℕ} {s₁ s₂ x₁ x₂ e : ℝ → ℝ} (h : IsForwardSolution r γ s₁ s₂ x₁ x₂ e)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ s₁ u + x₂ u) (r.v₁ - r.k₂ * x₂ t) (Ici 0) t :=
  ((h.ds₁ t ht).fun_add (h.dx₂ t ht)).congr_deriv (by ring)

/-! ## The instance -/

/-- `γ = 2` is used with these rates: `v₁ = 1/4`, all other constants `1`. -/
def instanceRates : Rates where
  v₁ := 1 / 4
  k₁ := 1
  km₁ := 1
  k₂ := 1
  k₃ := 1
  km₃ := 1
  v₂ := 1

theorem field_instance (z : Phase) :
    field instanceRates 2 z =
      (fX z.1 z.2.2.1 z.2.2.2.1, fY z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2,
        fB z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2, fC z.1 z.2.2.1 z.2.2.2.1,
        fE z.2.1 z.2.2.1 z.2.2.2.2) := by
  simp only [field, instanceRates, fX, fY, fB, fC, fE, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (push_cast; ring)

/-- The five equations of the instance, with every term written out, on a
set `S` of times. -/
structure SolOn (S : Set ℝ) (x y b c e : ℝ → ℝ) : Prop where
  dx : ∀ s ∈ S, HasDerivWithinAt x (fX (x s) (b s) (c s)) S s
  dy : ∀ s ∈ S, HasDerivWithinAt y (fY (y s) (b s) (c s) (e s)) S s
  db : ∀ s ∈ S, HasDerivWithinAt b (fB (x s) (y s) (b s) (c s) (e s)) S s
  dc : ∀ s ∈ S, HasDerivWithinAt c (fC (x s) (b s) (c s)) S s
  de : ∀ s ∈ S, HasDerivWithinAt e (fE (y s) (b s) (e s)) S s

theorem solOn_of_phase {z : ℝ → Phase} {S : Set ℝ}
    (hz : ∀ s ∈ S, HasDerivWithinAt z (field instanceRates 2 (z s)) S s) :
    SolOn S (fun u ↦ (z u).1) (fun u ↦ (z u).2.1) (fun u ↦ (z u).2.2.1)
      (fun u ↦ (z u).2.2.2.1) (fun u ↦ (z u).2.2.2.2) := by
  have key : ∀ s ∈ S, HasDerivWithinAt z
      (fX (z s).1 (z s).2.2.1 (z s).2.2.2.1,
        fY (z s).2.1 (z s).2.2.1 (z s).2.2.2.1 (z s).2.2.2.2,
        fB (z s).1 (z s).2.1 (z s).2.2.1 (z s).2.2.2.1 (z s).2.2.2.2,
        fC (z s).1 (z s).2.2.1 (z s).2.2.2.1,
        fE (z s).2.1 (z s).2.2.1 (z s).2.2.2.2) S s := by
    intro s hs
    have h1 := hz s hs
    rwa [field_instance] at h1
  exact ⟨fun s hs ↦ (hasDerivWithinAt_coords (key s hs)).1,
    fun s hs ↦ (hasDerivWithinAt_coords (key s hs)).2.1,
    fun s hs ↦ (hasDerivWithinAt_coords (key s hs)).2.2.1,
    fun s hs ↦ (hasDerivWithinAt_coords (key s hs)).2.2.2.1,
    fun s hs ↦ (hasDerivWithinAt_coords (key s hs)).2.2.2.2⟩

namespace SolOn

variable {S T : Set ℝ} {x y b c e : ℝ → ℝ}

theorem mono (h : SolOn S x y b c e) (hTS : T ⊆ S) : SolOn T x y b c e :=
  ⟨fun s hs ↦ (h.dx s (hTS hs)).mono hTS, fun s hs ↦ (h.dy s (hTS hs)).mono hTS,
   fun s hs ↦ (h.db s (hTS hs)).mono hTS, fun s hs ↦ (h.dc s (hTS hs)).mono hTS,
   fun s hs ↦ (h.de s (hTS hs)).mono hTS⟩

theorem hasDerivWithinAt_phase (h : SolOn S x y b c e) {s : ℝ} (hs : s ∈ S) :
    HasDerivWithinAt (fun u ↦ ((x u, y u, b u, c u, e u) : Phase))
      (field instanceRates 2 (x s, y s, b s, c s, e s)) S s := by
  rw [field_instance]
  exact (h.dx s hs).prodMk ((h.dy s hs).prodMk ((h.db s hs).prodMk
    ((h.dc s hs).prodMk (h.de s hs))))

/-- The derivative of the first barrier function along a solution. -/
theorem hasDeriv_G1 (h : SolOn S x y b c e) {s : ℝ} (hs : s ∈ S) :
    HasDerivWithinAt (fun u ↦ G1 (x u) (b u) (c u))
      (G1dot (x s) (y s) (b s) (c s) (e s)) S s := by
  have hx := h.dx s hs
  have hb := h.db s hs
  have hc := h.dc s hs
  have h1 := ((hx.fun_pow 2).fun_mul (hb.fun_add hc)).fun_sub
    ((hx.fun_mul hb).div_const 2)
  refine h1.congr_deriv ?_
  unfold G1dot
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]

/-- The derivative of the second barrier function along a solution. -/
theorem hasDeriv_G2 (h : SolOn S x y b c e) {s : ℝ} (hs : s ∈ S) :
    HasDerivWithinAt (fun u ↦ G2 (x u) (y u))
      (G2dot (x s) (y s) (b s) (c s) (e s)) S s := by
  have hx := h.dx s hs
  have hy := h.dy s hs
  have h1 := (hx.fun_pow 2).fun_mul hy
  refine h1.congr_deriv ?_
  unfold G2dot
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]

end SolOn

/-! ### The trapping region -/

/-- The set of admissible initial conditions; it is also the trapping region.
`G1 x b c = x² (b + c - b/(2x))` and `G2 x y = x² y`. -/
structure InitialData (x y b c e : ℝ) : Prop where
  hx : 100 ≤ x
  hy : 0 < y
  hb : 0 < b
  hc : 0 < c
  hcons : e + b + c = 1
  hG1 : G1 x b c ≤ 1
  hG2 : G2 x y ≤ 4

/-- What is known at time `t` about a trajectory that started at
`(x₀, ·, ·, c₀, ·)` in the trapping region. -/
structure Tight (x₀ c₀ t x y b c e : ℝ) : Prop where
  hx : x₀ ≤ x
  hxc : x + c ≤ x₀ + c₀ + t / 4
  hy : 0 < y
  hb : 0 < b
  hc : 0 < c
  hcons : e + b + c = 1
  hG1 : G1 x b c ≤ 1
  hG2 : G2 x y ≤ 4

theorem Tight.outer {x₀ c₀ t x y b c e : ℝ} (h : Tight x₀ c₀ t x y b c e)
    (hx₀ : 100 ≤ x₀) : Outer x y b c e :=
  ⟨by linarith [h.hx], h.hy.le, h.hb.le, h.hc.le, h.hcons,
    by linarith [h.hG1], by linarith [h.hG2]⟩

theorem Tight.initialData {x₀ c₀ t x y b c e : ℝ}
    (h : Tight x₀ c₀ t x y b c e) (hx₀ : 100 ≤ x₀) : InitialData x y b c e :=
  ⟨by linarith [h.hx], h.hy, h.hb, h.hc, h.hcons, h.hG1, h.hG2⟩

/-- **A priori estimate.**  A solution on `[0, t]` that starts in the
trapping region and stays in the auxiliary outer region is, at time `t`,
again in the trapping region. -/
theorem prefix_tight {x y b c e : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hsol : SolOn (Icc 0 t) x y b c e)
    (hy₀ : 0 < y 0) (hb₀ : 0 < b 0) (hc₀ : 0 < c 0)
    (hcons₀ : e 0 + b 0 + c 0 = 1)
    (hG1₀ : G1 (x 0) (b 0) (c 0) ≤ 1) (hG2₀ : G2 (x 0) (y 0) ≤ 4)
    (hK : ∀ s ∈ Icc (0 : ℝ) t, 99 ≤ x s ∧ x s ≤ M ∧ 0 ≤ y s ∧ 0 ≤ b s ∧
      0 ≤ c s ∧ G1 (x s) (b s) (c s) ≤ 3 / 2 ∧ G2 (x s) (y s) ≤ 5) :
    Tight (x 0) (c 0) t (x t) (y t) (b t) (c t) (e t) := by
  have hend : t ∈ Icc (0 : ℝ) t := right_mem_Icc.mpr ht
  have hconsAll : ∀ s ∈ Icc (0 : ℝ) t, e s + b s + c s = 1 := by
    intro s hs
    have h := eq_initial_of_deriv_eq_zero_on_Icc
      (f := fun u ↦ e u + b u + c u)
      (f' := fun u ↦ fE (y u) (b u) (e u) + fB (x u) (y u) (b u) (c u) (e u)
        + fC (x u) (b u) (c u))
      (fun u hu ↦ ((hsol.de u hu).fun_add (hsol.db u hu)).fun_add (hsol.dc u hu))
      (fun u _ ↦ fE_add_fB_add_fC _ _ _ _ _) s hs
    exact (show e s + b s + c s = e 0 + b 0 + c 0 from h).trans hcons₀
  have hO : ∀ s ∈ Icc (0 : ℝ) t, Outer (x s) (y s) (b s) (c s) (e s) := by
    intro s hs
    obtain ⟨h1, _, h3, h4, h5, h6, h7⟩ := hK s hs
    exact ⟨h1, h3, h4, h5, hconsAll s hs, h6, h7⟩
  have hx : x 0 ≤ x t :=
    initial_le_of_deriv_nonneg_on_Icc hsol.dx
      (fun s hs ↦ by linarith [(hO s hs).fX_lower]) t hend
  have hxc : x t + c t ≤ x 0 + c 0 + t / 4 := by
    have hg : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivWithinAt (fun u : ℝ ↦ x 0 + c 0 + u / 4) (0 + 1 / 4)
          (Icc (0 : ℝ) t) s := by
      intro s _
      exact ((hasDerivAt_const s (x 0 + c 0)).fun_add
        ((hasDerivAt_id' s).div_const 4)).hasDerivWithinAt
    have h := le_of_deriv_le_on_Icc
      (f := fun u ↦ x u + c u)
      (f' := fun u ↦ fX (x u) (b u) (c u) + fC (x u) (b u) (c u))
      (g := fun u : ℝ ↦ x 0 + c 0 + u / 4) (g' := fun _ ↦ 0 + 1 / 4)
      (fun u hu ↦ (hsol.dx u hu).fun_add (hsol.dc u hu)) hg (by simp)
      (fun u hu ↦ by
        show fX (x u) (b u) (c u) + fC (x u) (b u) (c u) ≤ 0 + 1 / 4
        rw [fX_add_fC]
        linarith [(hO u hu).hc]) t hend
    exact h
  have hy : 0 < y t :=
    pos_of_deriv_ge_neg_mul_on_Icc (M := 3) ht hsol.dy
      (fun s hs ↦ (hO s hs).fY_ge) hy₀
  have hb : 0 < b t :=
    pos_of_deriv_ge_neg_mul_on_Icc (M := M + 1) ht hsol.db (fun s hs ↦ by
      have h1 := (hO s hs).fB_ge
      have h2 : 0 ≤ (M - x s) * b s :=
        mul_nonneg (by linarith [(hK s hs).2.1]) (hO s hs).hb
      nlinarith) hb₀
  have hc : 0 < c t :=
    pos_of_deriv_ge_neg_mul_on_Icc (M := 2) ht hsol.dc
      (fun s hs ↦ (hO s hs).fC_ge) hc₀
  have hG1 : G1 (x t) (b t) (c t) ≤ 1 := by
    have h := upper_bound_of_hasDerivWithinAt_neg_above_on_Icc
      (fun u ↦ G1 (x u) (b u) (c u))
      (fun u ↦ G1dot (x u) (y u) (b u) (c u) (e u)) 1 0 t ht
      (fun s hs ↦ hsol.hasDeriv_G1 hs)
      (fun s hs h1 ↦ (hO s hs).G1dot_neg h1)
    exact h.trans (max_le hG1₀ le_rfl)
  have hG2 : G2 (x t) (y t) ≤ 4 := by
    have h := upper_bound_of_hasDerivWithinAt_neg_above_on_Icc
      (fun u ↦ G2 (x u) (y u))
      (fun u ↦ G2dot (x u) (y u) (b u) (c u) (e u)) 4 0 t ht
      (fun s hs ↦ hsol.hasDeriv_G2 hs)
      (fun s hs h4 ↦ (hO s hs).G2dot_neg h4)
    exact h.trans (max_le hG2₀ le_rfl)
  exact ⟨hx, hxc, hy, hb, hc, hconsAll t hend, hG1, hG2⟩

/-! ### Existence on every finite horizon -/

/-- The closed, bounded auxiliary region used for the continuation
argument. -/
def outerSet (M : ℝ) : Set Phase :=
  {z | 99 ≤ z.1 ∧ z.1 ≤ M ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2.1 ∧ 0 ≤ z.2.2.2.1 ∧
    -1 ≤ z.2.2.2.2 ∧ z.2.2.2.2 ≤ 2 ∧
    G1 z.1 z.2.2.1 z.2.2.2.1 ≤ 3 / 2 ∧ G2 z.1 z.2.1 ≤ 5}

theorem isClosed_outerSet (M : ℝ) : IsClosed (outerSet M) := by
  unfold outerSet G1 G2
  simp only [ofPred_and]
  repeat' apply IsClosed.inter
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

theorem outerSet_subset_closedBall (M : ℝ) :
    outerSet M ⊆ closedBall (0 : Phase) M := by
  rintro ⟨x, y, b, c, e⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hbc := mass_le h1 h4 h5 h8
  have hy : y ≤ 1 := by
    unfold G2 at h9
    have hx2 : (0 : ℝ) ≤ x ^ 2 - 5 := by nlinarith
    nlinarith [mul_nonneg h3 hx2]
  rw [mem_closedBall_zero_iff]
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem outerSet_mem_nhds {M : ℝ} {z : Phase} (h1 : 99 < z.1) (h2 : z.1 < M)
    (h3 : 0 < z.2.1) (h4 : 0 < z.2.2.1) (h5 : 0 < z.2.2.2.1)
    (h6 : -1 < z.2.2.2.2) (h7 : z.2.2.2.2 < 2)
    (h8 : G1 z.1 z.2.2.1 z.2.2.2.1 < 3 / 2) (h9 : G2 z.1 z.2.1 < 5) :
    outerSet M ∈ 𝓝 z := by
  have hopen : IsOpen {w : Phase | 99 < w.1 ∧ w.1 < M ∧ 0 < w.2.1 ∧
      0 < w.2.2.1 ∧ 0 < w.2.2.2.1 ∧ -1 < w.2.2.2.2 ∧ w.2.2.2.2 < 2 ∧
      G1 w.1 w.2.2.1 w.2.2.2.1 < 3 / 2 ∧ G2 w.1 w.2.1 < 5} := by
    unfold G1 G2
    simp only [ofPred_and]
    repeat' apply IsOpen.inter
    all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
  refine mem_of_superset (hopen.mem_nhds ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩) ?_
  rintro w ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  exact ⟨a1.le, a2.le, a3.le, a4.le, a5.le, a6.le, a7.le, a8.le, a9.le⟩

/-- A phase-space solution on `[0, t]` that starts in the trapping region and
stays in the auxiliary region is in the trapping region at time `t`. -/
theorem tight_of_phase {x₀ y₀ b₀ c₀ e₀ : ℝ}
    (h₀ : InitialData x₀ y₀ b₀ c₀ e₀) {z : ℝ → Phase} {t M : ℝ} (ht : 0 ≤ t)
    (hz₀ : z 0 = (x₀, y₀, b₀, c₀, e₀))
    (hz : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt z (field instanceRates 2 (z s)) (Icc (0 : ℝ) t) s)
    (hK : ∀ s ∈ Icc (0 : ℝ) t, z s ∈ outerSet M) :
    Tight x₀ c₀ t (z t).1 (z t).2.1 (z t).2.2.1 (z t).2.2.2.1 (z t).2.2.2.2 := by
  have h := prefix_tight (M := M) ht (solOn_of_phase hz)
    (by rw [hz₀]; exact h₀.hy) (by rw [hz₀]; exact h₀.hb)
    (by rw [hz₀]; exact h₀.hc) (by rw [hz₀]; exact h₀.hcons)
    (by rw [hz₀]; exact h₀.hG1) (by rw [hz₀]; exact h₀.hG2)
    (fun s hs ↦ by
      obtain ⟨a1, a2, a3, a4, a5, _, _, a8, a9⟩ := hK s hs
      exact ⟨a1, a2, a3, a4, a5, a8, a9⟩)
  rw [hz₀] at h
  exact h

theorem exists_solution_Icc {x₀ y₀ b₀ c₀ e₀ : ℝ}
    (h₀ : InitialData x₀ y₀ b₀ c₀ e₀) {T : ℝ} (hT : 0 ≤ T) :
    ∃ z : ℝ → Phase, z 0 = (x₀, y₀, b₀, c₀, e₀) ∧
      (∀ s ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt z (field instanceRates 2 (z s)) (Icc (0 : ℝ) T) s) ∧
      ∀ s ∈ Icc (0 : ℝ) T, z s ∈ outerSet (x₀ + T + 2) := by
  have hx₀ := h₀.hx
  have hmass₀ : b₀ + c₀ ≤ 1 / 1000 :=
    mass_le (by linarith) h₀.hb.le h₀.hc.le (by linarith [h₀.hG1])
  have hR : 0 < x₀ + T + 2 := by linarith
  refine exists_solution_Icc_of_trap (field_contDiff instanceRates 2)
    (isClosed_outerSet _) hR (outerSet_subset_closedBall _) ?_ hT ?_
  · show 99 ≤ x₀ ∧ x₀ ≤ x₀ + T + 2 ∧ 0 ≤ y₀ ∧ 0 ≤ b₀ ∧ 0 ≤ c₀ ∧ -1 ≤ e₀ ∧
      e₀ ≤ 2 ∧ G1 x₀ b₀ c₀ ≤ 3 / 2 ∧ G2 x₀ y₀ ≤ 5
    have := h₀.hcons
    have := h₀.hb
    have := h₀.hc
    refine ⟨by linarith, by linarith, h₀.hy.le, h₀.hb.le, h₀.hc.le, by linarith,
      by linarith, by linarith [h₀.hG1], by linarith [h₀.hG2]⟩
  · intro z hz₀ t ht hz hK
    have h := tight_of_phase h₀ ht.1 hz₀ hz hK
    have hmass := (h.outer hx₀).mass
    have h1 := h.hx
    have h2 := h.hxc
    have h3 := h.hcons
    have h4 := h.hb
    have h5 := h.hc
    have h6 := ht.2
    have h7 := ht.1
    have h8 := h₀.hb
    exact outerSet_mem_nhds (by linarith) (by linarith) h.hy h.hb h.hc
      (by linarith) (by linarith) (by linarith [h.hG1]) (by linarith [h.hG2])

/-! ### Global existence and invariance of the trapping region -/

theorem exists_global {x₀ y₀ b₀ c₀ e₀ : ℝ} (h₀ : InitialData x₀ y₀ b₀ c₀ e₀) :
    ∃ z : ℝ → Phase, z 0 = (x₀, y₀, b₀, c₀, e₀) ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt z (field instanceRates 2 (z t)) (Ici (0 : ℝ)) t) ∧
      ∀ t, 0 ≤ t →
        Tight x₀ c₀ t (z t).1 (z t).2.1 (z t).2.2.1 (z t).2.2.2.1 (z t).2.2.2.2 := by
  obtain ⟨Z, hZ₀, hZ⟩ := exists_solution_Ici_of_forall_Icc
    (field_contDiff instanceRates 2) (x₀, y₀, b₀, c₀, e₀) (fun T hT ↦ by
      obtain ⟨z, hz₀, hz, _⟩ := exists_solution_Icc h₀ hT
      exact ⟨z, hz₀, hz⟩)
  refine ⟨Z, hZ₀, hZ, ?_⟩
  intro t ht
  obtain ⟨w, hw₀, hw, hwK⟩ := exists_solution_Icc h₀ ht
  have heq : EqOn Z w (Icc (0 : ℝ) t) :=
    eqOn_Icc_of_contDiff_one (field_contDiff instanceRates 2)
      (by rw [hZ₀, hw₀])
      (fun s hs ↦ (hZ s hs.1).mono Icc_subset_Ici_self) hw
  rw [heq (right_mem_Icc.mpr ht)]
  exact tight_of_phase h₀ ht hw₀ hw hwK

/-- **Invariance.**  Every solution of the instance on `[0, ∞)` that starts
in the trapping region stays in it. -/
theorem SolOn.tight {x y b c e : ℝ → ℝ} (hsol : SolOn (Ici 0) x y b c e)
    (h₀ : InitialData (x 0) (y 0) (b 0) (c 0) (e 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tight (x 0) (c 0) t (x t) (y t) (b t) (c t) (e t) := by
  obtain ⟨Z, hZ₀, hZ, hZt⟩ := exists_global h₀
  have heq := eqOn_Ici_of_contDiff_one (field_contDiff instanceRates 2)
    (y := Z) (z := fun u ↦ ((x u, y u, b u, c u, e u) : Phase))
    hZ₀ hZ (fun u hu ↦ hsol.hasDerivWithinAt_phase hu) (mem_Ici.mpr ht)
  have h := hZt t ht
  rw [heq] at h
  exact h

/-! ### Asymptotics -/

/-- Lower bound for the substrate: if `t ≥ 0` and a solution of the instance
stays in `Outer` on `[0, t]`, then
`x(t) + c(t) - 7/x(t) ≥ x(0) + c(0) - 7/x(0) + t/4`. -/
theorem lower_linear {x y b c e : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hsol : SolOn (Icc 0 t) x y b c e)
    (hO : ∀ s ∈ Icc (0 : ℝ) t, Outer (x s) (y s) (b s) (c s) (e s)) :
    x 0 + c 0 - 7 / x 0 + t / 4 ≤ x t + c t - 7 / x t := by
  have hW : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun u ↦ x u + c u - 7 / x u)
        (fX (x s) (b s) (c s) + fC (x s) (b s) (c s)
          - (0 * x s - 7 * fX (x s) (b s) (c s)) / x s ^ 2)
        (Icc (0 : ℝ) t) s := by
    intro s hs
    exact ((hsol.dx s hs).fun_add (hsol.dc s hs)).fun_sub
      ((hasDerivWithinAt_const s _ (7 : ℝ)).fun_div (hsol.dx s hs)
        (ne_of_gt (hO s hs).x_pos))
  have hg : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun u : ℝ ↦ x 0 + c 0 - 7 / x 0 + u / 4) (0 + 1 / 4)
        (Icc (0 : ℝ) t) s := by
    intro s _
    exact ((hasDerivAt_const s (x 0 + c 0 - 7 / x 0)).fun_add
      ((hasDerivAt_id' s).div_const 4)).hasDerivWithinAt
  have hbound : ∀ s ∈ Icc (0 : ℝ) t, (0 : ℝ) + 1 / 4 ≤
      fX (x s) (b s) (c s) + fC (x s) (b s) (c s)
        - (0 * x s - 7 * fX (x s) (b s) (c s)) / x s ^ 2 := by
    intro s hs
    have hO' := hO s hs
    have hxpos := hO'.x_pos
    have hq : c s ≤ 7 * fX (x s) (b s) (c s) / x s ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact hO'.mass_flux
    have hid : (0 * x s - 7 * fX (x s) (b s) (c s)) / x s ^ 2 =
        -(7 * fX (x s) (b s) (c s) / x s ^ 2) := by ring
    rw [fX_add_fC, hid]
    linarith
  have h := le_of_deriv_le_on_Icc hg hW (by simp) hbound t (right_mem_Icc.mpr ht)
  simpa using h

/-- The conclusions of the runaway theorem for one trajectory. -/
structure RunsAway (x y b c e : ℝ → ℝ) : Prop where
  /-- The trajectory stays in the trapping region, and is positive. -/
  region : ∀ t, 0 ≤ t → 0 < y t ∧ 0 < b t ∧ 0 < c t ∧ 0 < e t ∧
    e t + b t + c t = 1 ∧ 100 ≤ x t ∧
    x t ^ 2 * (b t + c t - b t / (2 * x t)) ≤ 1 ∧ x t ^ 2 * y t ≤ 4
  /-- The substrate follows the input `t / 4` up to a bounded error. -/
  linear : ∀ t, 0 ≤ t → |x t - (x 0 + t / 4)| ≤ 1 / 10
  x_atTop : Tendsto x atTop atTop
  x_div : Tendsto (fun t ↦ x t / t) atTop (𝓝 (1 / 4))
  /-- The right-hand side of the substrate equation tends to the input. -/
  x_rate : Tendsto (fun t ↦ 1 / 4 - x t * b t + c t) atTop (𝓝 (1 / 4))
  y_zero : Tendsto y atTop (𝓝 0)
  b_zero : Tendsto b atTop (𝓝 0)
  c_zero : Tendsto c atTop (𝓝 0)
  e_one : Tendsto e atTop (𝓝 1)

theorem SolOn.runsAway {x y b c e : ℝ → ℝ} (hsol : SolOn (Ici 0) x y b c e)
    (h₀ : InitialData (x 0) (y 0) (b 0) (c 0) (e 0)) : RunsAway x y b c e := by
  have hx₀ := h₀.hx
  have hT : ∀ t, 0 ≤ t → Tight (x 0) (c 0) t (x t) (y t) (b t) (c t) (e t) :=
    fun t ht ↦ hsol.tight h₀ ht
  have hO : ∀ t, 0 ≤ t → Outer (x t) (y t) (b t) (c t) (e t) :=
    fun t ht ↦ (hT t ht).outer hx₀
  have hmass₀ : b 0 + c 0 ≤ 1 / 1000 := by simpa using (hO 0 le_rfl).mass
  -- two-sided linear bound
  have hlin : ∀ t, 0 ≤ t → |x t - (x 0 + t / 4)| ≤ 1 / 10 := by
    intro t ht
    have hup := (hT t ht).hxc
    have hct := (hT t ht).hc
    have hmt := (hO t ht).mass
    have hbt := (hT t ht).hb
    have hlow := lower_linear ht (hsol.mono Icc_subset_Ici_self)
      (fun s hs ↦ hO s hs.1)
    have h7 : 7 / x 0 ≤ 7 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h7t : 0 ≤ 7 / x t := by
      have := (hO t ht).x_pos
      positivity
    have hc0 := h₀.hc
    have hb0 := h₀.hb
    rw [abs_le]
    constructor <;> linarith
  have hxlow : ∀ t, 0 ≤ t → x 0 - 1 / 10 + t / 4 ≤ x t := by
    intro t ht
    have := (abs_le.mp (hlin t ht)).1
    linarith
  have hxTop : Tendsto x atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left atTop (x 0 - 1 / 10)
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hxlow t ht
  have hinv : Tendsto (fun t ↦ 4 / x t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hxTop
  -- pointwise bounds by `4 / x`
  have hyb : ∀ t, 0 ≤ t → y t ≤ 4 / x t := by
    intro t ht
    have hO' := hO t ht
    have hxpos := hO'.x_pos
    rw [le_div_iff₀ hxpos]
    have hG2 := (hT t ht).hG2
    unfold G2 at hG2
    have h2 : 0 ≤ y t * x t * (x t - 1) :=
      mul_nonneg (mul_nonneg hO'.hy hO'.x_nonneg) (by linarith [hO'.hx])
    nlinarith
  have hmb : ∀ t, 0 ≤ t → b t + c t ≤ 4 / x t := by
    intro t ht
    have hO' := hO t ht
    have hxpos := hO'.x_pos
    rw [le_div_iff₀ hxpos]
    have := hO'.x_mul_mass
    nlinarith
  have hxb : ∀ t, 0 ≤ t → x t * b t ≤ 4 / x t := by
    intro t ht
    have hO' := hO t ht
    have hxpos := hO'.x_pos
    rw [le_div_iff₀ hxpos]
    have h1 := hO'.x_sq_mul_mass
    have h2 : 0 ≤ x t ^ 2 * c t := mul_nonneg (sq_nonneg _) hO'.hc
    nlinarith
  have hy0 : Tendsto y atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hT t ht).hy.le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hyb t ht
  have hb0 : Tendsto b atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hT t ht).hb.le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      linarith [hmb t ht, (hT t ht).hc]
  have hc0 : Tendsto c atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hT t ht).hc.le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      linarith [hmb t ht, (hT t ht).hb]
  have hxb0 : Tendsto (fun t ↦ x t * b t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonneg (hO t ht).x_nonneg (hT t ht).hb.le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hxb t ht
  have he1 : Tendsto e atTop (𝓝 1) := by
    have h1 : Tendsto (fun t ↦ 1 - b t - c t) atTop (𝓝 (1 - 0 - 0)) :=
      (tendsto_const_nhds.sub hb0).sub hc0
    rw [sub_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linarith [(hT t ht).hcons]
  have hrate : Tendsto (fun t ↦ 1 / 4 - x t * b t + c t) atTop (𝓝 (1 / 4)) := by
    have h1 : Tendsto (fun t ↦ 1 / 4 - x t * b t + c t) atTop
        (𝓝 (1 / 4 - 0 + 0)) := (tendsto_const_nhds.sub hxb0).add hc0
    simpa using h1
  have hdiv : Tendsto (fun t ↦ x t / t) atTop (𝓝 (1 / 4)) := by
    have hlo : Tendsto (fun t : ℝ ↦ (x 0 - 1 / 10) / t + 1 / 4) atTop
        (𝓝 (0 + 1 / 4)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    have hhi : Tendsto (fun t : ℝ ↦ (x 0 + 1 / 10) / t + 1 / 4) atTop
        (𝓝 (0 + 1 / 4)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    rw [zero_add] at hlo hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h1 := (abs_le.mp (hlin t ht.le)).1
      have hid : (x 0 - 1 / 10) / t + 1 / 4 = (x 0 - 1 / 10 + t / 4) / t := by
        field_simp
      rw [hid]
      exact div_le_div_of_nonneg_right (by linarith) ht.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h1 := (abs_le.mp (hlin t ht.le)).2
      have hid : (x 0 + 1 / 10) / t + 1 / 4 = (x 0 + 1 / 10 + t / 4) / t := by
        field_simp
      rw [hid]
      exact div_le_div_of_nonneg_right (by linarith) ht.le
  refine ⟨?_, hlin, hxTop, hdiv, hrate, hy0, hb0, hc0, he1⟩
  intro t ht
  have h := hT t ht
  have hO' := hO t ht
  have hxne : x t ≠ 0 := ne_of_gt hO'.x_pos
  refine ⟨h.hy, h.hb, h.hc, by linarith [hO'.e_lower], h.hcons,
    by linarith [h.hx], ?_, h.hG2⟩
  rw [G1_eq_div hxne]
  exact h.hG1

/-! ## Headline statements -/

/-- The five equations of the instance on `[0, ∞)`, every term written out.
With `x = s₁`, `y = s₂`, `b = x₁`, `c = x₂` these are equations (1)–(5) for
`γ = 2`, `v₁ = 1/4` and all other rate constants equal to `1`
(`solvesInstance_iff_isForwardSolution`). -/
def SolvesInstance (x y b c e : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt x (1 / 4 - x t * b t + c t) (Ici 0) t ∧
    HasDerivWithinAt y (c t - 2 * y t ^ 2 * e t + 2 * b t - y t) (Ici 0) t ∧
    HasDerivWithinAt b (-(x t * b t) + 2 * c t + y t ^ 2 * e t - b t) (Ici 0) t ∧
    HasDerivWithinAt c (x t * b t - 2 * c t) (Ici 0) t ∧
    HasDerivWithinAt e (-(y t ^ 2 * e t) + b t) (Ici 0) t

theorem solvesInstance_iff_solOn {x y b c e : ℝ → ℝ} :
    SolvesInstance x y b c e ↔ SolOn (Ici 0) x y b c e :=
  ⟨fun h ↦ ⟨fun s hs ↦ (h s hs).1, fun s hs ↦ (h s hs).2.1,
      fun s hs ↦ (h s hs).2.2.1, fun s hs ↦ (h s hs).2.2.2.1,
      fun s hs ↦ (h s hs).2.2.2.2⟩,
    fun h t ht ↦ ⟨h.dx t ht, h.dy t ht, h.db t ht, h.dc t ht, h.de t ht⟩⟩

/-- The written-out equations are the general Selkov system at the instance
rate constants. -/
theorem solvesInstance_iff_isForwardSolution {x y b c e : ℝ → ℝ} :
    SolvesInstance x y b c e ↔ IsForwardSolution instanceRates 2 x y b c e := by
  constructor
  · intro h
    refine ⟨fun t ht ↦ (h t ht).1.congr_deriv ?_,
      fun t ht ↦ (h t ht).2.1.congr_deriv ?_,
      fun t ht ↦ (h t ht).2.2.1.congr_deriv ?_,
      fun t ht ↦ (h t ht).2.2.2.1.congr_deriv ?_,
      fun t ht ↦ (h t ht).2.2.2.2.congr_deriv ?_⟩
    all_goals (simp only [instanceRates]; push_cast; ring)
  · intro h t ht
    refine ⟨(h.ds₁ t ht).congr_deriv ?_, (h.ds₂ t ht).congr_deriv ?_,
      (h.dx₁ t ht).congr_deriv ?_, (h.dx₂ t ht).congr_deriv ?_,
      (h.de t ht).congr_deriv ?_⟩
    all_goals (simp only [instanceRates]; push_cast; ring)

/-- For `t > 0` the derivatives of a solution are ordinary two-sided
derivatives. -/
theorem SolvesInstance.hasDerivAt {x y b c e : ℝ → ℝ}
    (h : SolvesInstance x y b c e) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (1 / 4 - x t * b t + c t) t ∧
    HasDerivAt y (c t - 2 * y t ^ 2 * e t + 2 * b t - y t) t ∧
    HasDerivAt b (-(x t * b t) + 2 * c t + y t ^ 2 * e t - b t) t ∧
    HasDerivAt c (x t * b t - 2 * c t) t ∧
    HasDerivAt e (-(y t ^ 2 * e t) + b t) t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h t ht.le
  have hn : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
  exact ⟨h1.hasDerivAt hn, h2.hasDerivAt hn, h3.hasDerivAt hn,
    h4.hasDerivAt hn, h5.hasDerivAt hn⟩

/-- **Runaway in the five-variable Selkov model (structured form).**
For every initial condition in the trapping region there is a solution on
`[0, ∞)`; it has all the properties collected in `RunsAway`; and it is the
only solution with these initial values. -/
theorem selkov_instance_runaway
    (x₀ y₀ b₀ c₀ e₀ : ℝ) (hx₀ : 100 ≤ x₀) (hy₀ : 0 < y₀) (hb₀ : 0 < b₀)
    (hc₀ : 0 < c₀) (hE : e₀ + b₀ + c₀ = 1)
    (hH : x₀ ^ 2 * (b₀ + c₀ - b₀ / (2 * x₀)) ≤ 1) (hY : x₀ ^ 2 * y₀ ≤ 4) :
    ∃ x y b c e : ℝ → ℝ,
      (x 0 = x₀ ∧ y 0 = y₀ ∧ b 0 = b₀ ∧ c 0 = c₀ ∧ e 0 = e₀) ∧
      SolvesInstance x y b c e ∧
      RunsAway x y b c e ∧
      ∀ x' y' b' c' e' : ℝ → ℝ,
        (x' 0 = x₀ ∧ y' 0 = y₀ ∧ b' 0 = b₀ ∧ c' 0 = c₀ ∧ e' 0 = e₀) →
        SolvesInstance x' y' b' c' e' →
        ∀ t, 0 ≤ t →
          x' t = x t ∧ y' t = y t ∧ b' t = b t ∧ c' t = c t ∧ e' t = e t := by
  have hx0ne : x₀ ≠ 0 := by linarith
  have h₀ : InitialData x₀ y₀ b₀ c₀ e₀ :=
    ⟨hx₀, hy₀, hb₀, hc₀, hE, by rw [← G1_eq_div hx0ne]; exact hH, hY⟩
  obtain ⟨Z, hZ₀, hZ, _⟩ := exists_global h₀
  have hsol := solOn_of_phase hZ
  refine ⟨fun u ↦ (Z u).1, fun u ↦ (Z u).2.1, fun u ↦ (Z u).2.2.1,
    fun u ↦ (Z u).2.2.2.1, fun u ↦ (Z u).2.2.2.2, ?_, ?_, ?_, ?_⟩
  · simp only [hZ₀, and_self]
  · exact solvesInstance_iff_solOn.mpr hsol
  · apply hsol.runsAway
    show InitialData (Z 0).1 (Z 0).2.1 (Z 0).2.2.1 (Z 0).2.2.2.1 (Z 0).2.2.2.2
    rw [hZ₀]
    exact h₀
  · intro x' y' b' c' e' hinit hsol' t ht
    have hs' := solvesInstance_iff_solOn.mp hsol'
    have heq := eqOn_Ici_of_contDiff_one (field_contDiff instanceRates 2)
      (y := fun u ↦ ((x' u, y' u, b' u, c' u, e' u) : Phase)) (z := Z)
      (by
        show ((x' 0, y' 0, b' 0, c' 0, e' 0) : Phase) = Z 0
        rw [hZ₀, hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2.1, hinit.2.2.2.2])
      (fun u hu ↦ hs'.hasDerivWithinAt_phase hu) hZ (mem_Ici.mpr ht)
    exact ⟨congrArg (·.1) heq, congrArg (·.2.1) heq, congrArg (·.2.2.1) heq,
      congrArg (·.2.2.2.1) heq, congrArg (·.2.2.2.2) heq⟩

/-- **Runaway in the five-variable Selkov model (self-contained form).**

Consider the Selkov mass-action system with cooperativity `γ = 2`, input
`v₁ = 1/4`, all other rate constants `1`, written for `x = s₁` (substrate),
`y = s₂` (product), `b = x₁`, `c = x₂`, `e` (enzyme states).  Take any initial
values with `y₀, b₀, c₀ > 0`, total enzyme `e₀ + b₀ + c₀ = 1`, `x₀ ≥ 100`,
`x₀² (b₀ + c₀ - b₀/(2x₀)) ≤ 1` and `x₀² y₀ ≤ 4`.  Then there are functions
`x, y, b, c, e : ℝ → ℝ` with these initial values such that

* at every `t ≥ 0` each has, within `[0, ∞)`, the derivative given by the
  five equations;
* for every `t ≥ 0` all of `y, b, c, e` are positive, the enzyme total is `1`,
  and the three inequalities defining the region still hold;
* `|x(t) - (x₀ + t/4)| ≤ 1/10` for every `t ≥ 0`; in particular `x → ∞`,
  `x(t)/t → 1/4` and the right-hand side of the `x` equation tends to `1/4`;
* `y, b, c → 0` and `e → 1`;
* any other five functions that satisfy the same five differential equations
  on `[0, ∞)` and have the same initial values agree with them for all
  `t ≥ 0`. -/
theorem selkov_instance_runaway_explicit
    (x₀ y₀ b₀ c₀ e₀ : ℝ) (hx₀ : 100 ≤ x₀) (hy₀ : 0 < y₀) (hb₀ : 0 < b₀)
    (hc₀ : 0 < c₀) (hE : e₀ + b₀ + c₀ = 1)
    (hH : x₀ ^ 2 * (b₀ + c₀ - b₀ / (2 * x₀)) ≤ 1) (hY : x₀ ^ 2 * y₀ ≤ 4) :
    ∃ x y b c e : ℝ → ℝ,
      (x 0 = x₀ ∧ y 0 = y₀ ∧ b 0 = b₀ ∧ c 0 = c₀ ∧ e 0 = e₀) ∧
      (∀ t, 0 ≤ t →
        HasDerivWithinAt x (1 / 4 - x t * b t + c t) (Ici 0) t ∧
        HasDerivWithinAt y (c t - 2 * y t ^ 2 * e t + 2 * b t - y t) (Ici 0) t ∧
        HasDerivWithinAt b (-(x t * b t) + 2 * c t + y t ^ 2 * e t - b t)
          (Ici 0) t ∧
        HasDerivWithinAt c (x t * b t - 2 * c t) (Ici 0) t ∧
        HasDerivWithinAt e (-(y t ^ 2 * e t) + b t) (Ici 0) t) ∧
      (∀ t, 0 ≤ t → 0 < y t ∧ 0 < b t ∧ 0 < c t ∧ 0 < e t ∧
        e t + b t + c t = 1 ∧ 100 ≤ x t ∧
        x t ^ 2 * (b t + c t - b t / (2 * x t)) ≤ 1 ∧ x t ^ 2 * y t ≤ 4) ∧
      (∀ t, 0 ≤ t → |x t - (x₀ + t / 4)| ≤ 1 / 10) ∧
      Tendsto x atTop atTop ∧
      Tendsto (fun t ↦ x t / t) atTop (𝓝 (1 / 4)) ∧
      Tendsto (fun t ↦ 1 / 4 - x t * b t + c t) atTop (𝓝 (1 / 4)) ∧
      Tendsto y atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧ Tendsto c atTop (𝓝 0) ∧
      Tendsto e atTop (𝓝 1) ∧
      ∀ x' y' b' c' e' : ℝ → ℝ,
        (x' 0 = x₀ ∧ y' 0 = y₀ ∧ b' 0 = b₀ ∧ c' 0 = c₀ ∧ e' 0 = e₀) →
        (∀ t, 0 ≤ t →
          HasDerivWithinAt x' (1 / 4 - x' t * b' t + c' t) (Ici 0) t ∧
          HasDerivWithinAt y' (c' t - 2 * y' t ^ 2 * e' t + 2 * b' t - y' t)
            (Ici 0) t ∧
          HasDerivWithinAt b' (-(x' t * b' t) + 2 * c' t + y' t ^ 2 * e' t - b' t)
            (Ici 0) t ∧
          HasDerivWithinAt c' (x' t * b' t - 2 * c' t) (Ici 0) t ∧
          HasDerivWithinAt e' (-(y' t ^ 2 * e' t) + b' t) (Ici 0) t) →
        ∀ t, 0 ≤ t →
          x' t = x t ∧ y' t = y t ∧ b' t = b t ∧ c' t = c t ∧ e' t = e t := by
  obtain ⟨x, y, b, c, e, hinit, hsol, hrun, huniq⟩ :=
    selkov_instance_runaway x₀ y₀ b₀ c₀ e₀ hx₀ hy₀ hb₀ hc₀ hE hH hY
  refine ⟨x, y, b, c, e, hinit, hsol, hrun.region, ?_, hrun.x_atTop, hrun.x_div,
    hrun.x_rate, hrun.y_zero, hrun.b_zero, hrun.c_zero, hrun.e_one, huniq⟩
  intro t ht
  have h := hrun.linear t ht
  rwa [hinit.1] at h

/-- At the same rate constants the system has a positive steady state with
total enzyme `1`: `(s₁, s₂, x₁, x₂, e) = (34/3, 1/4, 3/68, 1/4, 12/17)`.  So
the runaway solutions are not caused by the absence of an equilibrium. -/
theorem instance_steadyState :
    field instanceRates 2 (34 / 3, 1 / 4, 3 / 68, 1 / 4, 12 / 17) = 0 ∧
      (12 / 17 + 3 / 68 + 1 / 4 : ℝ) = 1 := by
  refine ⟨?_, by norm_num⟩
  rw [field_instance]
  simp only [fX, fY, fB, fC, fE, Prod.mk_eq_zero]
  norm_num

/-- The admissible initial conditions contain a nonempty open set of
`(x, y, b, c)`-space (with `e = 1 - b - c`). -/
def initialOpenSet : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 100 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧
    G1 p.1 p.2.2.1 p.2.2.2 < 1 ∧ G2 p.1 p.2.1 < 4}

theorem isOpen_initialOpenSet : IsOpen initialOpenSet := by
  unfold initialOpenSet G1 G2
  simp only [ofPred_and]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

theorem initialOpenSet_nonempty : initialOpenSet.Nonempty := by
  refine ⟨(200, 1 / 1000000, 1 / 1000000, 1 / 1000000), ?_⟩
  simp only [initialOpenSet, G1, G2, mem_ofPred_eq]
  norm_num

theorem initialData_of_mem_initialOpenSet {p : ℝ × ℝ × ℝ × ℝ}
    (hp : p ∈ initialOpenSet) :
    InitialData p.1 p.2.1 p.2.2.1 p.2.2.2 (1 - p.2.2.1 - p.2.2.2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  exact ⟨h1.le, h2, h3, h4, by ring, h5.le, h6.le⟩

end SelkovRunaway
