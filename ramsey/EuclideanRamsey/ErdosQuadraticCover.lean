import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Certificates for spherical colourings avoiding arithmetic progressions

For arXiv:2611.12360, §3.3 ("The 21-term bound"), a rational squared spacing `u` gives real
quadratic sequences `u * k^2 + β * k + γ`. Red means membership in an
interval of length `s` modulo a positive period `p`.

A cell records a rational interval for `β` and a path of lifted points
`-u*k² - β*k + p*z` from 0 to p, with gaps at most s. Checking the two
endpoints suffices because the gaps are affine. The path need not be
sorted, and may omit redundant points. A chain of cells covers one
period in β. The soundness theorem quantifies over all real β and γ,
including the endpoints and ties in the circular order.
-/

namespace EuclideanRamsey.ErdosQuadraticCover

abbrev Lift := ℕ × ℤ

structure Cell where
  lo : ℚ
  hi : ℚ
  middle : List Lift

def path (c : Cell) : List Lift := (0, 0) :: (c.middle ++ [(0, 1)])

def liftQ (p u b : ℚ) (a : Lift) : ℚ :=
  -u * (a.1 : ℚ)^2 - b * a.1 + p * a.2

def liftR (p u b : ℝ) (a : Lift) : ℝ :=
  -u * (a.1 : ℝ)^2 - b * a.1 + p * a.2

theorem cast_lift (p u b : ℚ) (a : Lift) :
    (liftQ p u b a : ℝ) = liftR p u b a := by
  simp [liftQ, liftR]

def CellOK (p s u : ℚ) (M : ℕ) (c : Cell) : Prop :=
  c.lo ≤ c.hi ∧ (∀ a ∈ path c, a.1 < M) ∧
    (path c).IsChain (fun a b =>
      liftQ p u c.lo b ≤ liftQ p u c.lo a + s ∧
      liftQ p u c.hi b ≤ liftQ p u c.hi a + s)

instance (p s u : ℚ) (M : ℕ) (c : Cell) : Decidable (CellOK p s u M c) := by
  unfold CellOK
  infer_instance

def Bounds (p : ℚ) : ℚ → List Cell → Prop
  | b, [] => p ≤ b
  | b, c :: cs => c.lo ≤ b ∧ b ≤ c.hi ∧ Bounds p c.hi cs

instance (p b : ℚ) (cs : List Cell) : Decidable (Bounds p b cs) := by
  induction cs generalizing b with
  | nil => exact inferInstanceAs (Decidable (p ≤ b))
  | cons c cs ih =>
    exact @instDecidableAnd _ _ (inferInstanceAs (Decidable (c.lo ≤ b)))
      (@instDecidableAnd _ _ (inferInstanceAs (Decidable (b ≤ c.hi))) (ih c.hi))

/-- The cell chain covers every real parameter in the indicated half-open interval. -/
theorem bounds_cover {p : ℚ} :
    ∀ (cs : List Cell) (b : ℚ), Bounds p b cs →
      ∀ (x : ℝ), (b : ℝ) ≤ x → x < p →
        ∃ c ∈ cs, (c.lo : ℝ) ≤ x ∧ x ≤ c.hi := by
  intro cs
  induction cs with
  | nil =>
    intro b h x hx hp
    have h' : (p : ℝ) ≤ b := by exact_mod_cast h
    linarith
  | cons c cs ih =>
    intro b h x hx hp
    obtain ⟨h1, h2, h3⟩ := h
    by_cases hle : x ≤ (c.hi : ℝ)
    · have h1' : (c.lo : ℝ) ≤ b := by exact_mod_cast h1
      exact ⟨c, by simp, h1'.trans hx, hle⟩
    · obtain ⟨d, hd, hdl, hdh⟩ := ih c.hi h3 x (le_of_not_ge hle) hp
      exact ⟨d, by simp [hd], hdl, hdh⟩

theorem gap_of_endpoint {p s u : ℚ} {c : Cell} {a b : Lift} {β : ℝ}
    (hl : (c.lo : ℝ) ≤ β) (hh : β ≤ c.hi)
    (h : liftQ p u c.lo b ≤ liftQ p u c.lo a + s ∧
      liftQ p u c.hi b ≤ liftQ p u c.hi a + s) :
    liftR p u β b ≤ liftR p u β a + s := by
  have h₁ := (show (liftQ p u c.lo b : ℝ) ≤ ((liftQ p u c.lo a + s : ℚ) : ℝ)
    by exact_mod_cast h.1)
  have h₂ := (show (liftQ p u c.hi b : ℝ) ≤ ((liftQ p u c.hi a + s : ℚ) : ℝ)
    by exact_mod_cast h.2)
  push_cast at h₁ h₂
  rw [cast_lift, cast_lift] at h₁ h₂
  unfold liftR at *
  by_cases hle : (a.1 : ℝ) ≤ b.1
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hle)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (le_of_not_ge hle))]

/-- A path starting below a target and ending above it, with each forward
gap at most s, has a point at distance in [0,s) below the target. -/
theorem chain_hits {α : Type*} (t : α → ℝ) (s γ : ℝ) (a : α) (l : List α)
    (hchain : (a :: l).IsChain (fun x y => t y ≤ t x + s))
    (hl : t a ≤ γ) (hh : γ < t ((a :: l).getLast (by simp))) :
    ∃ b ∈ a :: l, t b ≤ γ ∧ γ < t b + s := by
  induction l generalizing a with
  | nil => simp at hh; linarith
  | cons b ls ih =>
    obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hchain
    by_cases h : γ < t b
    · exact ⟨a, by simp, hl, h.trans_le hab⟩
    · have hhh : γ < t ((b :: ls).getLast (by simp)) := by
        simpa using hh
      obtain ⟨x, hx, hxl, hxh⟩ := ih b hrest (le_of_not_gt h) hhh
      exact ⟨x, by simp [hx], hxl, hxh⟩

/-- The half-open real stripe of width s repeated with period p. -/
def Red (p s x : ℝ) : Prop :=
  ∃ z : ℤ, 0 ≤ x - p * z ∧ x - p * z < s

theorem mod_representative {p : ℝ} (hp : 0 < p) (x : ℝ) :
    ∃ z : ℤ, 0 ≤ x - p * z ∧ x - p * z < p := by
  refine ⟨⌊x / p⌋, ?_, ?_⟩
  · have h := (le_div_iff₀ hp).mp (Int.floor_le (x / p))
    linarith
  · have h := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / p))
    linarith

/-- A checked cover implies a red point in every quadratic sequence of
length M with leading coefficient u, for arbitrary real β and γ. -/
theorem quadratic_hits {p s u : ℚ} {M : ℕ} (hp : 0 < p) (cs : List Cell)
    (hc : Bounds p 0 cs) (hcell : ∀ c ∈ cs, CellOK p s u M c)
    (β γ : ℝ) : ∃ k : ℕ, k < M ∧ Red p s ((u : ℝ) * k^2 + β * k + γ) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  obtain ⟨j, hj0, hj1⟩ := mod_representative hp' β
  obtain ⟨z, hz0, hz1⟩ := mod_representative hp' γ
  let β' := β - (p : ℝ) * j
  let γ' := γ - (p : ℝ) * z
  obtain ⟨c, hc, hcl, hch⟩ := bounds_cover cs 0 hc β' (by simpa [β'] using hj0) hj1
  obtain ⟨_, hidx, hchain⟩ := hcell c hc
  let t := liftR p u β'
  have hrchain : (path c).IsChain (fun a b => t b ≤ t a + s) :=
    hchain.imp (fun _ _ h => gap_of_endpoint hcl hch h)
  have hstart : t (0, 0) ≤ γ' := by simpa [t, liftR, γ'] using hz0
  have hend : γ' < t (((0, 0) :: (c.middle ++ [(0, 1)]) : List Lift).getLast (by simp)) := by
    simpa [t, liftR, γ', List.getLast_append] using hz1
  obtain ⟨a, ha, hal, hah⟩ :=
    chain_hits t s γ' (0, 0) (c.middle ++ [(0, 1)]) hrchain hstart hend
  refine ⟨a.1, hidx a ha, a.2 + z + j * (a.1 : ℤ), ?_, ?_⟩
  · dsimp [t, liftR, β', γ'] at hal
    push_cast
    nlinarith
  · dsimp [t, liftR, β', γ'] at hah
    push_cast
    nlinarith

/-- If 2R lies in [2s,p-2s] modulo p, no quadratic of leading
coefficient R can have all three initial terms in the red stripe. -/
theorem no_red_three_mod {p s R : ℝ} (hp : 0 < p) (w : ℤ)
    (hl : 2*s ≤ 2*R - p*w) (hh : 2*R - p*w ≤ p - 2*s) (β γ : ℝ) :
    ¬ (Red p s γ ∧ Red p s (R+β+γ) ∧ Red p s (4*R+2*β+γ)) := by
  rintro ⟨⟨a, ha0, ha1⟩, ⟨b, hb0, hb1⟩, ⟨c, hc0, hc1⟩⟩
  let m : ℤ := a - 2*b + c - w
  have hlow : -2*s < 2*R - p*w - p*m := by
    dsimp [m]
    push_cast
    linarith
  have hhigh : 2*R - p*w - p*m < 2*s := by
    dsimp [m]
    push_cast
    linarith
  by_cases hm : m ≤ 0
  · have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le hm']
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hm')]

theorem no_red_three {p s R : ℝ} (hp : 0 < p) (hl : 2*s ≤ 2*R)
    (hh : 2*R ≤ p - 2*s) (β γ : ℝ) :
    ¬ (Red p s γ ∧ Red p s (R+β+γ) ∧ Red p s (4*R+2*β+γ)) :=
  no_red_three_mod hp 0 (by simpa using hl) (by simpa using hh) β γ

/-- For integer period and width, the red stripe is exactly the paper's
floor-modulo colouring (arXiv:2611.12360, equation labelled eq:color). -/
theorem red_iff_floor {p s : ℤ} (hp : 0 < p) (hsp : s ≤ p) (x : ℝ) :
    Red (p : ℝ) (s : ℝ) x ↔ ⌊x⌋ % p < s := by
  have floor_sub (z : ℤ) : ⌊x - (p : ℝ) * z⌋ = ⌊x⌋ - p*z := by
    rw [← Int.cast_mul, Int.floor_sub_intCast]
  constructor
  · rintro ⟨z, hz0, hz1⟩
    have h0 : 0 ≤ ⌊x - (p : ℝ) * z⌋ := by
      exact Int.le_floor.mpr (by simpa using hz0)
    have h1 : ⌊x - (p : ℝ) * z⌋ < s := Int.floor_lt.mpr hz1
    rw [floor_sub] at h0 h1
    have hmod := Int.emod_eq_of_lt h0 (h1.trans_le hsp)
    rw [Int.sub_mul_emod_self_left] at hmod
    exact hmod.trans_lt h1
  · intro hx
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
    obtain ⟨z, hz0, hz1⟩ := mod_representative hp' x
    have h0 : 0 ≤ ⌊x - (p : ℝ) * z⌋ := by
      exact Int.le_floor.mpr (by simpa using hz0)
    have h1 : ⌊x - (p : ℝ) * z⌋ < p := Int.floor_lt.mpr hz1
    rw [floor_sub] at h0 h1
    have hmod := Int.emod_eq_of_lt h0 h1
    rw [Int.sub_mul_emod_self_left] at hmod
    refine ⟨z, hz0, Int.floor_lt.mp ?_⟩
    rwa [floor_sub, ← hmod]

section Euclidean

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_sq_progression (x v : E) (k : ℕ) :
    ‖x + (k : ℝ) • v‖^2 =
      ‖v‖^2 * (k : ℝ)^2 + (2 * ⟪x, v⟫_ℝ) * k + ‖x‖^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ))]
  ring

/-- A two-colouring, represented by its red set, avoiding a red unit-spaced
three-term progression and a blue M-term progression of squared spacing q.
Every progression is parameterised by its first point and step vector. -/
def Avoids (red : E → Prop) (q : ℝ) (M : ℕ) : Prop :=
  (∀ x v : E, ‖v‖^2 = 1 → ∃ k : ℕ, k < 3 ∧ ¬ red (x + (k : ℝ) • v)) ∧
  (∀ x v : E, ‖v‖^2 = q → ∃ k : ℕ, k < M ∧ red (x + (k : ℝ) • v))

/-- A certificate for quadratic stripe coverage gives the Euclidean Ramsey
non-arrow statement for every real inner-product space. Multiplying squared
norms by R effects the paper's rescaling without a square-root calculation. -/
theorem spherical_avoids {p s R u q : ℚ} {M : ℕ} (hp : 0 < p) (w : ℤ)
    (hlo : 2*s ≤ 2*R - p*w) (hhi : 2*R - p*w ≤ p - 2*s) (hu : R*q = u)
    (cs : List Cell) (hc : Bounds p 0 cs)
    (hcell : ∀ c ∈ cs, CellOK p s u M c) :
    Avoids (fun x : E => Red p s ((R : ℝ) * ‖x‖^2)) q M := by
  have hlo' : 2*(s : ℝ) ≤ 2*(R : ℝ) - (p : ℝ)*w := by exact_mod_cast hlo
  have hhi' : 2*(R : ℝ) - (p : ℝ)*w ≤ (p : ℝ) - 2*(s : ℝ) := by exact_mod_cast hhi
  have hu' : (R : ℝ)*(q : ℝ) = (u : ℝ) := by exact_mod_cast hu
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  constructor
  · intro x v hv
    by_contra! h
    have heq (k : ℕ) : (R : ℝ) * ‖x + (k : ℝ) • v‖^2 =
        (R : ℝ)*(k : ℝ)^2 + (2*(R : ℝ)*⟪x,v⟫_ℝ)*k + (R : ℝ)*‖x‖^2 := by
      rw [norm_sq_progression, hv]
      ring
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    simp only [heq] at h0 h1 h2
    norm_num at h0 h1 h2
    apply no_red_three_mod hp' w hlo' hhi' (2*(R : ℝ)*⟪x,v⟫_ℝ) ((R : ℝ)*‖x‖^2)
    refine ⟨h0, h1, ?_⟩
    convert h2 using 1
    ring
  · intro x v hv
    obtain ⟨k, hk, hred⟩ :=
      quadratic_hits hp cs hc hcell (2*(R : ℝ)*⟪x,v⟫_ℝ) ((R : ℝ)*‖x‖^2)
    refine ⟨k, hk, ?_⟩
    change Red p s ((R : ℝ) * ‖x + (k : ℝ) • v‖^2)
    rw [norm_sq_progression, hv]
    convert hred using 1
    linear_combination (k : ℝ)^2 * hu'

/-- The spherical colouring, red = true. The scale is the red squared
spacing in the unscaled construction. -/
noncomputable def colour (p s : ℕ) (R : ℝ) (x : E) : Bool :=
  decide (⌊R * ‖x‖^2⌋ % (p : ℤ) < (s : ℤ))

omit [InnerProductSpace ℝ E] in
theorem colour_true_iff {p s : ℕ} (hp : 0 < p) (hs : s ≤ p) (R : ℝ) (x : E) :
    colour p s R x = true ↔ Red p s (R * ‖x‖^2) := by
  rw [colour, decide_eq_true_eq]
  exact (red_iff_floor (by exact_mod_cast hp) (by exact_mod_cast hs) _).symm

end Euclidean

end EuclideanRamsey.ErdosQuadraticCover
