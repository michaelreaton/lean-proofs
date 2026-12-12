module

public import MertensDisproof.MertensDisproofGlue
public import MertensDisproof.MertensDisproofOneSided

@[expose] public section

/-!
# Lower bounds for `ζ` near the critical line from the existing cell cover

The kernel-checked coarse cells (`MertensCert/Coarse*.lean`) cover the critical segment
`0 ≤ t ≤ T` by *clear* discs, on which the enclosure of `D ζ` stays away from `0` with integer
slack, and *holes*, on which the derivative guard makes `ζ` injective.  Here we extract
quantitative statements from the same boolean checks (no new kernel computation):

* clear item: `|ζ(1/2 + it)| ≥ 1/(D Q²)`;
* hole: `|ζ(z) - ζ(w)| ≥ (R/D) |z - w|` on the hole disc;
* (with the shrunk-hole link check) the linked fine zero lies `1/2048` inside its hole.

Then `ζ` is bounded below on the thin strip `|Re s - 1/2| ≤ δ` by
`min(m₀, m₁ · |s - ρ|)` for the nearest listed zero `ρ`, using `|ζ'| ≤ 56000` near the line
to move off the line.
-/

namespace MertensDisproof.MertensLocatedBound

open Complex Metric Set Filter Topology MertensDisproof

theorem zeta_le_7000 {s : ℂ} (hs₀ : 1 / 4 ≤ s.re) (hs₁ : s.re ≤ 3 / 4)
    (hsn : ‖s‖ ≤ 1000) : ‖riemannZeta s‖ ≤ 7000 := by
  have hne : s ≠ 1 := by intro h; norm_num [h] at hs₁
  have hEM := zeta_EM_bound (N := 1) (M := 1) (by norm_num) (by norm_num)
    (s := s) (by push_cast; linarith) hne
  simp [EMmain, betaB_one] at hEM
  have hd : (1 / 4 : ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.abs_re_le_norm (s - 1)
    simp only [sub_re, one_re] at h
    rw [abs_of_nonpos (by linarith)] at h
    linarith
  have hi : ‖(s - 1)⁻¹‖ ≤ 4 := by
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num) hd).trans_eq (by norm_num)
  have hR : 3 / 2 * s.re⁻¹ ≤ 6 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < s.re)]
    linarith
  have he := mul_le_mul hsn hR (by positivity : 0 ≤ (3 / 2 : ℝ) * s.re⁻¹)
    (by norm_num : (0 : ℝ) ≤ 1000)
  have ht := norm_sub_le (riemannZeta s - ((s - 1)⁻¹ + 2⁻¹)) ( - ((s - 1)⁻¹ + 2⁻¹))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at ht
  have hsum := norm_add_le ((s - 1)⁻¹) ((2 : ℂ)⁻¹)
  rw [norm_inv (2 : ℂ), norm_ofNat] at hsum
  linarith only [ht, hsum, hi, hEM, he]

/-- Uniform small-ball Cauchy bounds at the height of the existing certificates. -/
theorem zeta_derivatives_near_line {s : ℂ} (hs₀ : 3 / 8 ≤ s.re) (hs₁ : s.re ≤ 5 / 8)
    (hsn : ‖s‖ ≤ 999) (n : ℕ) :
    ‖iteratedDeriv n riemannZeta s‖ ≤ n.factorial * (7000 : ℝ) / (1 / 8) ^ n := by
  have hball : ∀ z ∈ closedBall s (1 / 8 : ℝ),
      (1 / 4 : ℝ) ≤ z.re ∧ z.re ≤ 3 / 4 ∧ ‖z‖ ≤ 1000 := by
    intro z hz
    have hn : ‖z - s‖ ≤ 1 / 8 := by rwa [mem_closedBall, dist_eq_norm] at hz
    have hΔ := (Complex.abs_re_le_norm (z - s)).trans hn
    rw [sub_re, abs_le] at hΔ
    have ht := norm_sub_le (z - s) (-s)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at ht
    exact ⟨by linarith [hΔ.1], by linarith [hΔ.2], by linarith⟩
  have hd : DiffContOnCl ℂ riemannZeta (ball s (1 / 8 : ℝ)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hz' := hball z (closure_ball_subset_closedBall hz)
    apply (differentiableAt_riemannZeta ?_).differentiableWithinAt
    intro h
    norm_num [h] at hz'
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ (by norm_num) hd (by
    intro z hz
    obtain ⟨hz₀, hz₁, hzn⟩ := hball z (sphere_subset_closedBall hz)
    exact zeta_le_7000 hz₀ hz₁ hzn)


theorem zeta_near_line_lipschitz {z w : ℂ}
    (hz₀ : 3 / 8 ≤ z.re) (hz₁ : z.re ≤ 5 / 8) (hzn : ‖z‖ ≤ 999)
    (hw₀ : 3 / 8 ≤ w.re) (hw₁ : w.re ≤ 5 / 8) (hwn : ‖w‖ ≤ 999) :
    ‖riemannZeta z - riemannZeta w‖ ≤ 56000 * ‖z - w‖ := by
  let S : Set ℂ := ({v : ℂ | 3 / 8 ≤ v.re} ∩ {v : ℂ | v.re ≤ 5 / 8}) ∩ closedBall 0 999
  have hS : Convex ℝ S :=
    (Convex.inter (convex_halfSpace_re_ge (r := (3 / 8 : ℝ)))
      (convex_halfSpace_re_le (r := (5 / 8 : ℝ)))).inter (convex_closedBall _ _)
  have hmem (v : ℂ) : v ∈ S ↔ (3 / 8 ≤ v.re ∧ v.re ≤ 5 / 8) ∧ ‖v‖ ≤ 999 := by
    simp [S, mem_closedBall, dist_zero_right]
  refine hS.norm_image_sub_le_of_norm_deriv_le (f := riemannZeta) ?_ ?_
    ((hmem w).mpr ⟨⟨hw₀, hw₁⟩, hwn⟩) ((hmem z).mpr ⟨⟨hz₀, hz₁⟩, hzn⟩)
  · intro v hv
    have h := ((hmem v).mp hv).1.2
    exact differentiableAt_riemannZeta (by intro he; norm_num [he] at h)
  · intro v hv
    obtain ⟨⟨h₀, h₁⟩, hn⟩ := (hmem v).mp hv
    have h := zeta_derivatives_near_line h₀ h₁ hn 1
    norm_num [iteratedDeriv_one] at h
    exact h


/-- The lower Lipschitz bound retained by the derivative guard in a zero cell. -/
theorem norm_sub_lower_of_deriv_approx {f : ℂ → ℂ} {c g : ℂ} {κ η : ℝ}
    (hf : ∀ v ∈ closedBall g η, DifferentiableAt ℂ f v)
    (hd : ∀ v ∈ closedBall g η, ‖deriv f v - c‖ ≤ κ)
    {x y : ℂ} (hx : x ∈ closedBall g η) (hy : y ∈ closedBall g η) :
    (‖c‖ - κ) * ‖y - x‖ ≤ ‖f y - f x‖ := by
  have h := lip_of_deriv_approx hf hd hx hy
  have he : c * (y - x) = (f y - f x) - ((f y - c * y) - (f x - c * x)) := by ring
  have hh := norm_sub_le (f y - f x) ((f y - c * y) - (f x - c * x))
  rw [← he, norm_mul] at hh
  linarith only [h, hh]

theorem norm_lower_of_enclosure {f : ℂ → ℂ} {cs : List GI} {E : ℕ} (hT : TM cs E f)
    {a b : ℕ} (hb : 0 < b) (hab : a ≤ b) {m v : ℂ}
    (hm : ‖m‖ ≤ (a : ℝ) / b) (hv : ‖v‖ ≤ (a : ℝ) / b) {h : ℝ} (hvm : ‖v - m‖ ≤ h) :
    ‖gpev cs m‖ ≤ ‖f v‖ + ((E : ℝ) + ‖pd1 cs m‖ * h + ((maj3 a b cs).2.2 : ℝ) * h * h) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hv1 : ‖v‖ ≤ 1 := hv.trans ((div_le_one hbr).mpr (by exact_mod_cast hab))
  have hE := hT v hv1
  have hp := gpev_sub_lin_le hb cs hm hv
  have hh : 0 ≤ h := (norm_nonneg _).trans hvm
  have hB : 0 ≤ ((maj3 a b cs).2.2 : ℝ) := Nat.cast_nonneg _
  have e : gpev cs m = gpev cs v - pd1 cs m * (v - m) -
      (gpev cs v - gpev cs m - pd1 cs m * (v - m)) := by ring
  have hb₀ := norm_sub_le (gpev cs v) (pd1 cs m * (v - m))
  rw [norm_mul] at hb₀
  have hb₁ := norm_sub_le (gpev cs v - pd1 cs m * (v - m))
    (gpev cs v - gpev cs m - pd1 cs m * (v - m))
  rw [← e] at hb₁
  have hb₂ := norm_sub_le (f v) (f v - gpev cs v)
  rw [sub_sub_cancel] at hb₂
  have hlin := mul_le_mul_of_nonneg_left hvm (norm_nonneg (pd1 cs m))
  have hsq : ((maj3 a b cs).2.2 : ℝ) * ‖v - m‖ * ‖v - m‖ ≤
      ((maj3 a b cs).2.2 : ℝ) * h * h := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hvm hB) hvm (norm_nonneg _)
      (mul_nonneg hB hh)
  linarith only [hE, hp, hb₀, hb₁, hb₂, hlin, hsq]

/-- A clear-cell integer guard carries a positive lower norm, using its
strict integer slack of at least one. -/
theorem clearChk_norm_lower {f : ℂ → ℂ} {cs : List GI} {E a b Q : ℕ}
    (hT : TM cs E f) (hQ : 0 < Q) (hb : 0 < b) (hab : a ≤ b) {Mn : ℤ} {hn : ℕ}
    (h : clearChk cs E a b Q (maj3 a b cs).2.2 Mn hn = true) {v : ℂ}
    (hv : ‖v - (Mn : ℂ) / (Q : ℂ)‖ ≤ (hn : ℝ) / Q) :
    1 / (Q : ℝ) ^ 2 ≤ ‖f v‖ := by
  obtain ⟨hdom, hineq⟩ := of_decide_eq_true h
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  obtain ⟨hm, hall⟩ := item_dom hQ hb hdom
  obtain ⟨s1, s2⟩ := bev2_sound Mn hQ cs
  rw [pev3_fst] at s1
  have k1 : ‖pd1 cs ((Mn : ℂ) / (Q : ℂ))‖ ≤
      ((n1 (bev2 Mn Q cs).2.1 + (bev2 Mn Q cs).2.2 : ℕ) : ℝ) := s2.norm_le
  have k2 : (nlow (bev2 Mn Q cs).1.1 : ℝ) - ((bev2 Mn Q cs).1.2 : ℝ) ≤
      ‖gpev cs ((Mn : ℂ) / (Q : ℂ))‖ := by
    have h1 := nlow_le (bev2 Mn Q cs).1.1
    have h2 := norm_sub_le (gpev cs ((Mn : ℂ) / (Q : ℂ)))
      (gpev cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).1.1)
    rw [sub_sub_cancel] at h2
    have h3 : ‖gpev cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).1.1‖ ≤
        ((bev2 Mn Q cs).1.2 : ℝ) := s1
    linarith
  have hi : (((E : ℝ) + ((bev2 Mn Q cs).1.2 : ℝ)) * Q * Q +
      ((n1 (bev2 Mn Q cs).2.1 + (bev2 Mn Q cs).2.2 : ℕ) : ℝ) * hn * Q +
        ((maj3 a b cs).2.2 : ℝ) * hn * hn) + 1 ≤ (nlow (bev2 Mn Q cs).1.1 : ℝ) * Q * Q := by
    exact_mod_cast Nat.succ_le_of_lt hineq
  have hscale : 1 / (Q : ℝ) ^ 2 + (E : ℝ) +
      ((bev2 Mn Q cs).1.2 : ℝ) +
      ((n1 (bev2 Mn Q cs).2.1 + (bev2 Mn Q cs).2.2 : ℕ) : ℝ) * (hn / (Q : ℝ)) +
      ((maj3 a b cs).2.2 : ℝ) * (hn / (Q : ℝ)) * (hn / (Q : ℝ)) ≤
      (nlow (bev2 Mn Q cs).1.1 : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < (Q : ℝ) * Q by positivity)).mp
    convert hi using 1 <;> field_simp <;> ring
  have hlin := mul_le_mul_of_nonneg_right k1 (show 0 ≤ (hn : ℝ) / Q by positivity)
  have hnorm := norm_lower_of_enclosure hT hb hab hm (hall v hv) hv
  linarith only [hscale, hlin, hnorm, k2]


theorem holeChk_norm_lower {f : ℂ → ℂ} {cs : List GI} {E a b Q : ℕ}
    (hf : ∀ v : ℂ, ‖v‖ ≤ 1 → DifferentiableAt ℂ f v) (hT : TM cs E f) (hQ : 0 < Q) {Mn : ℤ}
    {hn : ℕ} (h : holeChk cs E a b Q (maj3 a b cs).2.2 Mn hn = true) :
    ∀ x ∈ closedBall ((Mn : ℂ) / (Q : ℂ)) ((hn : ℝ) / Q),
      ∀ y ∈ closedBall ((Mn : ℂ) / (Q : ℂ)) ((hn : ℝ) / Q),
        ‖y - x‖ ≤ ‖f y - f x‖ := by
  obtain ⟨hab, hdom, hineq⟩ := of_decide_eq_true h
  have hb : 0 < b := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have habr : (a : ℝ) < b := by exact_mod_cast hab
  obtain ⟨hm, hall⟩ := item_dom hQ hb hdom
  obtain ⟨-, s2⟩ := bev2_sound Mn hQ cs
  have hball : ∀ v ∈ closedBall ((Mn : ℂ) / (Q : ℂ)) ((hn : ℝ) / Q), ‖v‖ ≤ (a : ℝ) / b := by
    intro v hv
    rw [mem_closedBall, dist_eq_norm] at hv
    exact hall v hv
  have hle1 : (a : ℝ) / b ≤ 1 := (div_le_one hbr).mpr habr.le
  let κ := (E : ℝ) * b / ((b : ℝ) - a) + ((maj3 a b cs).2.2 : ℝ) * ((hn : ℝ) / Q)
  let A := pd1 cs ((Mn : ℂ) / (Q : ℂ))
  have hd : ∀ v ∈ closedBall ((Mn : ℂ) / (Q : ℂ)) ((hn : ℝ) / Q),
      ‖deriv f v - A‖ ≤ κ := by
    intro v hv
    dsimp [A, κ]
    have h1 := deriv_approx hf hT hab hm (hball v hv)
    have h2 : ‖v - (Mn : ℂ) / (Q : ℂ)‖ ≤ (hn : ℝ) / Q := by
      rwa [mem_closedBall, dist_eq_norm] at hv
    have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (maj3 a b cs).2.2)
    linarith
  have hη : 1 ≤ ‖A‖ - κ := by
    dsimp [A, κ]
    have k1 : (nlow (bev2 Mn Q cs).2.1 : ℝ) - ((bev2 Mn Q cs).2.2 : ℝ) ≤
        ‖pd1 cs ((Mn : ℂ) / (Q : ℂ))‖ := by
      have h1 := nlow_le (bev2 Mn Q cs).2.1
      have h2 : ‖gz (bev2 Mn Q cs).2.1‖ ≤ ‖pd1 cs ((Mn : ℂ) / (Q : ℂ))‖ +
          ‖pd1 cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).2.1‖ := by
        have := norm_sub_le (pd1 cs ((Mn : ℂ) / (Q : ℂ)))
          (pd1 cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).2.1)
        rwa [sub_sub_cancel] at this
      have h3 : ‖pd1 cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).2.1‖ ≤
          ((bev2 Mn Q cs).2.2 : ℝ) := s2
      linarith
    have hi : (((E * b / (b - a) + 1 + ((maj3 a b cs).2.2 * hn / Q + 1) +
        (bev2 Mn Q cs).2.2 : ℕ)) : ℝ) + 1 ≤ (nlow (bev2 Mn Q cs).2.1 : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hineq
    have q1 := real_div_le_nat_div_succ (E * b) (by omega : 0 < b - a)
    have q2 := real_div_le_nat_div_succ ((maj3 a b cs).2.2 * hn) hQ
    have e1 : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := by
      rw [Nat.cast_sub hab.le]
    rw [e1] at q1
    have e2 : ((maj3 a b cs).2.2 : ℝ) * ((hn : ℝ) / Q) =
        (((maj3 a b cs).2.2 * hn : ℕ) : ℝ) / Q := by push_cast; ring
    rw [e2]
    push_cast at hi q1 q2 ⊢
    linarith

  intro x hx y hy
  have hl := norm_sub_lower_of_deriv_approx (fun v hv => hf v ((hball v hv).trans hle1)) hd hx hy
  exact (le_mul_of_one_le_left (norm_nonneg _) hη).trans hl

/-! ### Quantitative content of one coarse cell -/

/-- The change of variable of a coarse cell. -/
theorem cell_key {Tn Td R Q : ℕ} (hR : 0 < R) (hQ : 0 < Q) {m : ℤ} {r : ℕ} (s : ℂ)
    (hs : s ∈ closedBall (rho ((Tn : ℝ) / Td + (m : ℝ) / (R * Q))) ((r : ℝ) / (R * Q))) :
    (-I * (R : ℂ) * (s - cellS0 Tn Td)) ∈ closedBall ((m : ℂ) / (Q : ℂ)) ((r : ℝ) / Q) ∧
      sv (cellS0 Tn Td) R (-I * (R : ℂ) * (s - cellS0 Tn Td)) = s := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  constructor
  · rw [mem_closedBall, dist_eq_norm] at hs ⊢
    have e : -I * (R : ℂ) * (s - cellS0 Tn Td) - (m : ℂ) / (Q : ℂ) =
        -I * (R : ℂ) * (s - rho ((Tn : ℝ) / Td + (m : ℝ) / (R * Q))) := by
      have hQc : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
      unfold rho cellS0
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_natCast]
    have : (R : ℝ) * ((r : ℝ) / (R * Q)) = (r : ℝ) / Q := by
      field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left hs hRr.le
  · unfold sv
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

/-- What a coarse cell certifies quantitatively: on the covered stretch of the line every
point lies in an item; clear items give `|ζ| ≥ 1/(D Q²)`; on hole discs
`|z - w| ≤ D |ζ z - ζ w|`. -/
theorem coarse_bounds {D : ℕ} {logs : List (ℕ × ℤ × ℕ)} {bs : List (ℤ × ℕ)} {bbn bbd M : ℕ}
    {c : CP} (hlogs : ∀ x ∈ logs, LogValid D x) (hbs : BernList 2 bs)
    (hbb : betaB M / (M.factorial : ℝ) ≤ (bbn : ℝ) / bbd)
    (h : coarseChk D logs bs bbn bbd M c = true) :
    0 < c.R ∧ 0 < c.Q ∧
    (∀ t : ℝ, |t - (c.Tn : ℝ) / c.Td| * (c.R * c.Q) ≤ c.W →
        ∃ it ∈ c.items, |(t - (c.Tn : ℝ) / c.Td) * (c.R * c.Q) - (it.1 : ℝ)| ≤ (it.2.1 : ℝ) ∧
          (it.2.2 = false → 1 / ((D : ℝ) * (c.Q : ℝ) ^ 2) ≤ ‖riemannZeta (rho t)‖)) ∧
    ∀ it ∈ c.items, it.2.2 = true →
      ∀ z ∈ closedBall (rho ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / (c.R * c.Q)))
          ((it.2.1 : ℝ) / (c.R * c.Q)),
      ∀ w ∈ closedBall (rho ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / (c.R * c.Q)))
          ((it.2.1 : ℝ) / (c.R * c.Q)),
        ‖z - w‖ ≤ (D : ℝ) * ‖riemannZeta z - riemannZeta w‖ := by
  unfold coarseChk at h
  cases hz : zetaTM D c.R c.d c.N M c.Tn c.Td c.K c.ms c.fuel logs bs bbn bbd c.q with
  | none => rw [hz] at h; exact absurd h (by simp)
  | some r =>
    rw [hz] at h
    simp only at h
    obtain ⟨hD, hR, hne, hT⟩ := zetaTM_sound hlogs hbs hbb (cs := r.1) (E := r.2) hz
    have hE : Encl D c.R c.Tn c.Td r.1 r.2 := ⟨hD, hR, hne, hT⟩
    unfold coverChk at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hQ, hab⟩ := of_decide_eq_true h1
    have h3' : (c.W : ℤ) ≤ coverEnd (-(c.W : ℤ) - 1) c.items := of_decide_eq_true h3
    have hall : ∀ it ∈ c.items,
        itemChk r.1 r.2 c.a c.b c.Q (maj3 c.a c.b r.1).2.2 it = true :=
      List.all_eq_true.mp h2
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    have hRr : (0 : ℝ) < c.R := by exact_mod_cast hR
    have hQr : (0 : ℝ) < c.Q := by exact_mod_cast hQ
    have hR1 : (1 : ℝ) ≤ c.R := by exact_mod_cast hR
    refine ⟨hR, hQ, fun t ht => ?_, fun it hit hh => ?_⟩
    · set x : ℝ := (t - (c.Tn : ℝ) / c.Td) * c.R with hxdef
      have hx : |x * c.Q| ≤ (c.W : ℝ) := by
        rw [hxdef, abs_mul, abs_mul, abs_of_pos hRr, abs_of_pos hQr, mul_assoc]; exact ht
      have hx' := abs_le.mp hx
      have hlo : ((-(c.W : ℤ) - 1 : ℤ) : ℝ) < x * c.Q := by push_cast; linarith
      have hhi : x * c.Q ≤ (coverEnd (-(c.W : ℤ) - 1) c.items : ℝ) := by
        have : ((c.W : ℤ) : ℝ) ≤ (coverEnd (-(c.W : ℤ) - 1) c.items : ℝ) := by
          exact_mod_cast h3'
        push_cast at this; linarith
      obtain ⟨it, hmem, hit⟩ := cover_sound c.items _ _ hlo hhi
      have hit' : |(t - (c.Tn : ℝ) / c.Td) * (c.R * c.Q) - (it.1 : ℝ)| ≤ (it.2.1 : ℝ) := by
        rw [← mul_assoc]; exact hit
      refine ⟨it, hmem, hit', fun hnh => ?_⟩
      have hchk := hall it hmem
      unfold itemChk at hchk
      rw [hnh, if_neg (by simp)] at hchk
      have hv : ‖(x : ℂ) - (it.1 : ℂ) / (c.Q : ℂ)‖ ≤ (it.2.1 : ℝ) / c.Q := by
        have hQc : (c.Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
        have e : (x : ℂ) - (it.1 : ℂ) / (c.Q : ℂ) = (((x * c.Q - (it.1 : ℝ)) / c.Q : ℝ) : ℂ) := by
          push_cast; field_simp
        rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hQr]
        exact div_le_div_of_nonneg_right hit hQr.le
      have hl := clearChk_norm_lower hE.tm hQ (by omega) hab.le hchk hv
      have e2 : (D : ℂ) * cellF c.Tn c.Td c.R (x : ℂ) =
          (D : ℂ) * riemannZeta (rho t) := by
        simp only [cellF]
        rw [rho_eq_sv c.Tn c.Td hR t]
      rw [e2, norm_mul, Complex.norm_natCast] at hl
      rw [div_le_iff₀ (by positivity)]
      have : 1 / (c.Q : ℝ) ^ 2 * (c.Q : ℝ) ^ 2 = 1 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (c.Q : ℝ))]
    · have hchk := hall it hit
      unfold itemChk at hchk
      rw [if_pos hh] at hchk
      have hl := holeChk_norm_lower hE.diff hE.tm hQ hchk
      intro z hz w hw
      obtain ⟨m1, e1⟩ := cell_key hR hQ z hz
      obtain ⟨m2, e2⟩ := cell_key hR hQ w hw
      have k := hl _ m2 _ m1
      simp only [cellF] at k
      rw [e1, e2] at k
      have e3 : -I * (c.R : ℂ) * (z - cellS0 c.Tn c.Td) - -I * (c.R : ℂ) * (w - cellS0 c.Tn c.Td) =
          (-I * (c.R : ℂ)) * (z - w) := by ring
      have e4 : (D : ℂ) * riemannZeta z - (D : ℂ) * riemannZeta w =
          (D : ℂ) * (riemannZeta z - riemannZeta w) := by ring
      rw [e3, e4, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_natCast, Complex.norm_natCast] at k
      have : ‖z - w‖ ≤ (c.R : ℝ) * ‖z - w‖ := le_mul_of_one_le_left (norm_nonneg _) hR1
      linarith

/-! ### Shrunk holes: the linked zero lies `1/2048` inside its hole -/

/-- The coarse cell with every hole radius reduced by `R Q / 2048` (that is, by `1/2048`
in the `t`-variable). -/
def shrinkHoles (c : CP) : CP :=
  { c with items := c.items.map fun it =>
    (it.1, if it.2.2 then it.2.1 - c.R * c.Q / 2048 else it.2.1, it.2.2) }

/-- The geometry of a coarse cell: `Q = 65536`, and each hole has radius at least
`R Q / 2048`, which divides `R Q` exactly. -/
def geoChk (c : CP) : Bool :=
  decide (c.Q = 65536) && c.items.all fun it =>
    !it.2.2 || decide (c.R * c.Q / 2048 ≤ it.2.1 ∧ c.R * c.Q / 2048 * 2048 = c.R * c.Q)

theorem hole_link {g : FG} {fps : List FP} {gs : List ℝ} {c : CP}
    (hgs : List.Forall₂ (FineOK g) fps gs) (hTd : 0 < g.Td) (hDl : 0 < g.Dl) (hcTd : 0 < c.Td)
    (hR : 0 < c.R) (hQ : 0 < c.Q) (hgeo : geoChk c = true)
    (hl : linkChk g.Td g.Dl (fps.map FP.Tn) (shrinkHoles c) = true)
    {it : ℤ × ℕ × Bool} (hit : it ∈ c.items) (hh : it.2.2 = true) :
    ∃ γ ∈ gs, riemannZeta (rho γ) = 0 ∧
      |γ - ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / ((c.R : ℝ) * c.Q))| ≤
        (it.2.1 : ℝ) / ((c.R : ℝ) * c.Q) - 1 / 2048 := by
  unfold geoChk at hgeo
  rw [Bool.and_eq_true] at hgeo
  have hg := List.all_eq_true.mp hgeo.2 it hit
  rw [hh] at hg
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg
  obtain ⟨hk, hk2⟩ := hg
  have hit' : (it.1, it.2.1 - c.R * c.Q / 2048, true) ∈ (shrinkHoles c).items := by
    unfold shrinkHoles
    exact List.mem_map.mpr ⟨it, hit, by simp [hh]⟩
  obtain ⟨tn, htn, hle⟩ := linkChk_sound (c := shrinkHoles c) hTd hDl hcTd hR hQ hl hit' rfl
  simp only [shrinkHoles] at hle
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp htn
  obtain ⟨γ, hγ, hpγ⟩ := forall₂_mem_left hgs p hp
  refine ⟨γ, hγ, hpγ.2.2.2.1, ?_⟩
  have hcast : ((it.2.1 - c.R * c.Q / 2048 : ℕ) : ℝ) =
      (it.2.1 : ℝ) - ((c.R * c.Q / 2048 : ℕ) : ℝ) := Nat.cast_sub hk
  have hk2r : ((c.R * c.Q / 2048 : ℕ) : ℝ) * 2048 = (c.R : ℝ) * c.Q := by exact_mod_cast hk2
  have hRQ : (0 : ℝ) < (c.R : ℝ) * c.Q := by
    have : 0 < c.R * c.Q := Nat.mul_pos hR hQ
    exact_mod_cast this
  rw [hcast, sub_div] at hle
  have hkq : ((c.R * c.Q / 2048 : ℕ) : ℝ) / ((c.R : ℝ) * c.Q) = 1 / 2048 := by
    rw [← hk2r]
    have : ((c.R * c.Q / 2048 : ℕ) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hk2r; linarith
    field_simp
  rw [hkq] at hle
  have a1 := hpγ.1
  have a2 := abs_sub_le γ ((p.Tn : ℝ) / g.Td) ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / ((c.R : ℝ) * c.Q))
  linarith

/-! ### Lower bounds on the line and in a thin strip -/

theorem line_core {g : FG} {fps : List FP} {cells : List CP} {cD cM cBbn cBbd : ℕ}
    {cLogs : List (ℕ × ℤ × ℕ)} {cBs : List (ℤ × ℕ)} {start : ℤ × ℕ} {gs : List ℝ}
    (hcl : ∀ x ∈ cLogs, LogValid cD x) (hcb : BernList 2 cBs)
    (hcbb : betaB cM / (cM.factorial : ℝ) ≤ (cBbn : ℝ) / cBbd)
    (hcoarse : ∀ c ∈ cells, coarseChk cD cLogs cBs cBbn cBbd cM c = true)
    (hlink : ∀ c ∈ cells, linkChk g.Td g.Dl (fps.map FP.Tn) (shrinkHoles c) = true)
    (hgeo : ∀ c ∈ cells, geoChk c = true) (hcD : 0 < cD)
    (hTd : 0 < g.Td) (hDl : 0 < g.Dl) (hs1 : start.1 < 0) (hs2 : 0 < start.2)
    (hgs : List.Forall₂ (FineOK g) fps gs) {t : ℝ} (ht0 : 0 ≤ t)
    (htT : t ≤ ((chainEnd start cells).1 : ℝ) / (chainEnd start cells).2) :
    1 / ((cD : ℝ) * 2 ^ 32) ≤ ‖riemannZeta (rho t)‖ ∨
      ∃ γ ∈ gs, ∃ ctr rad : ℝ, riemannZeta (rho γ) = 0 ∧ |t - ctr| ≤ rad - 1 / 4096 ∧
        |γ - ctr| ≤ rad - 1 / 2048 ∧
        ∀ z ∈ closedBall (rho ctr) rad, ∀ w ∈ closedBall (rho ctr) rad,
          ‖z - w‖ ≤ (cD : ℝ) * ‖riemannZeta z - riemannZeta w‖ := by
  obtain ⟨-, hcover⟩ := chain_sound cells start hs2
  have hs2r : (0 : ℝ) < start.2 := by exact_mod_cast hs2
  have hstart : (start.1 : ℝ) / start.2 < t := by
    have : (start.1 : ℝ) < 0 := by exact_mod_cast hs1
    have : (start.1 : ℝ) / start.2 < 0 := div_neg_of_neg_of_pos this hs2r
    linarith
  have hcDr : (0 : ℝ) < cD := by exact_mod_cast hcD
  obtain ⟨c, hc, hcTd, hct⟩ := hcover t hstart htT
  obtain ⟨hR, hQ, g1, g2⟩ := coarse_bounds hcl hcb hcbb (hcoarse c hc)
  have hgc := hgeo c hc
  have hQ65 : c.Q = 65536 := by
    unfold geoChk at hgc; rw [Bool.and_eq_true] at hgc; exact of_decide_eq_true hgc.1
  obtain ⟨it, hit, hitb, hclr⟩ := g1 t hct
  have hRQ : (0 : ℝ) < (c.R : ℝ) * c.Q := by
    have : 0 < c.R * c.Q := Nat.mul_pos hR hQ
    exact_mod_cast this
  cases hh : it.2.2 with
  | false =>
    left
    have := hclr hh
    rw [hQ65] at this
    norm_num at this ⊢
    exact this
  | true =>
    obtain ⟨γ, hγ, hz, hγc⟩ := hole_link hgs hTd hDl hcTd hR hQ hgc (hlink c hc) hit hh
    set ctr : ℝ := (c.Tn : ℝ) / c.Td + (it.1 : ℝ) / ((c.R : ℝ) * c.Q) with hctr
    set rad : ℝ := (it.2.1 : ℝ) / ((c.R : ℝ) * c.Q) with hrad
    have htc : |t - ctr| ≤ rad := by
      have e : t - ctr = ((t - (c.Tn : ℝ) / c.Td) * ((c.R : ℝ) * c.Q) - (it.1 : ℝ)) /
          ((c.R : ℝ) * c.Q) := by
        rw [hctr]; field_simp; ring
      rw [e, abs_div, abs_of_pos hRQ]
      exact div_le_div_of_nonneg_right hitb hRQ.le
    have hball := g2 it hit hh
    by_cases h1 : |t - ctr| ≤ rad - 1 / 4096
    · exact Or.inr ⟨γ, hγ, ctr, rad, hz, h1, hγc, hball⟩
    · left
      have m1 : rho t ∈ closedBall (rho ctr) rad := by rw [mem_closedBall, dist_rho]; exact htc
      have m2 : rho γ ∈ closedBall (rho ctr) rad := by
        rw [mem_closedBall, dist_rho]; linarith
      have k := hball _ m1 _ m2
      rw [hz, sub_zero] at k
      have hd : ‖rho t - rho γ‖ = |t - γ| := by rw [← dist_eq_norm, dist_rho]
      rw [hd] at k
      have a1 := abs_sub_abs_le_abs_sub (t - ctr) (γ - ctr)
      have e : t - ctr - (γ - ctr) = t - γ := by ring
      rw [e] at a1
      have a2 : 1 / 4096 ≤ (cD : ℝ) * ‖riemannZeta (rho t)‖ := by linarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith

theorem norm_sub_rho {s : ℂ} : ‖s - rho s.im‖ = |s.re - 1 / 2| := by
  have e : s - rho s.im = ((s.re - 1 / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [rho]
  rw [e, Complex.norm_real, Real.norm_eq_abs]

theorem strip_lower_nonneg {g : FG} {fps : List FP} {cells : List CP} {cD cM cBbn cBbd : ℕ}
    {cLogs : List (ℕ × ℤ × ℕ)} {cBs : List (ℤ × ℕ)} {start : ℤ × ℕ} {gs : List ℝ}
    (hcl : ∀ x ∈ cLogs, LogValid cD x) (hcb : BernList 2 cBs)
    (hcbb : betaB cM / (cM.factorial : ℝ) ≤ (cBbn : ℝ) / cBbd)
    (hcoarse : ∀ c ∈ cells, coarseChk cD cLogs cBs cBbn cBbd cM c = true)
    (hlink : ∀ c ∈ cells, linkChk g.Td g.Dl (fps.map FP.Tn) (shrinkHoles c) = true)
    (hgeo : ∀ c ∈ cells, geoChk c = true) (hcD : 0 < cD)
    (hTd : 0 < g.Td) (hDl : 0 < g.Dl) (hs1 : start.1 < 0) (hs2 : 0 < start.2)
    (hgs : List.Forall₂ (FineOK g) fps gs) {δ : ℝ} (hδ : δ ≤ 1 / 4096) {s : ℂ}
    (hre : |s.re - 1 / 2| ≤ δ) (him0 : 0 ≤ s.im)
    (himT : s.im ≤ ((chainEnd start cells).1 : ℝ) / (chainEnd start cells).2)
    (him9 : s.im ≤ 900) :
    1 / ((cD : ℝ) * 2 ^ 32) - 56000 * δ ≤ ‖riemannZeta s‖ ∨
      ∃ γ ∈ gs, ‖s - rho γ‖ ≤ (cD : ℝ) * ‖riemannZeta s‖ := by
  have hd := norm_sub_rho (s := s)
  have hre' := abs_le.mp hre
  rcases line_core hcl hcb hcbb hcoarse hlink hgeo hcD hTd hDl hs1 hs2 hgs him0 himT with
    h | ⟨γ, hγ, ctr, rad, hz, h1, h2, hball⟩
  · left
    have hsn : ‖s‖ ≤ 999 := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg him0] at this
      have : |s.re| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      linarith
    have hrn : ‖rho s.im‖ ≤ 999 := by
      have := Complex.norm_le_abs_re_add_abs_im (rho s.im)
      rw [rho_re, rho_im, abs_of_nonneg him0] at this
      norm_num at this
      linarith
    have hL := zeta_near_line_lipschitz (z := rho s.im) (w := s) (by rw [rho_re]; norm_num)
      (by rw [rho_re]; norm_num) hrn (by linarith) (by linarith) hsn
    rw [norm_sub_rev (rho s.im) s, hd] at hL
    have ht := norm_sub_norm_le (riemannZeta (rho s.im)) (riemannZeta s)
    have : 56000 * |s.re - 1 / 2| ≤ 56000 * δ := by linarith
    linarith
  · right
    refine ⟨γ, hγ, ?_⟩
    have m1 : s ∈ closedBall (rho ctr) rad := by
      rw [mem_closedBall, dist_eq_norm]
      have := norm_sub_le_norm_sub_add_norm_sub s (rho s.im) (rho ctr)
      rw [← dist_eq_norm (rho s.im), dist_rho] at this
      linarith
    have m2 : rho γ ∈ closedBall (rho ctr) rad := by
      rw [mem_closedBall, dist_rho]; linarith
    have k := hball _ m1 _ m2
    rwa [hz, sub_zero] at k

theorem strip_lower {g : FG} {fps : List FP} {cells : List CP} {cD cM cBbn cBbd : ℕ}
    {cLogs : List (ℕ × ℤ × ℕ)} {cBs : List (ℤ × ℕ)} {start : ℤ × ℕ} {gs : List ℝ}
    (hcl : ∀ x ∈ cLogs, LogValid cD x) (hcb : BernList 2 cBs)
    (hcbb : betaB cM / (cM.factorial : ℝ) ≤ (cBbn : ℝ) / cBbd)
    (hcoarse : ∀ c ∈ cells, coarseChk cD cLogs cBs cBbn cBbd cM c = true)
    (hlink : ∀ c ∈ cells, linkChk g.Td g.Dl (fps.map FP.Tn) (shrinkHoles c) = true)
    (hgeo : ∀ c ∈ cells, geoChk c = true) (hcD : 0 < cD)
    (hTd : 0 < g.Td) (hDl : 0 < g.Dl) (hs1 : start.1 < 0) (hs2 : 0 < start.2)
    (hgs : List.Forall₂ (FineOK g) fps gs) {T : ℝ}
    (hTe : T ≤ ((chainEnd start cells).1 : ℝ) / (chainEnd start cells).2) (hT9 : T ≤ 900)
    {δ : ℝ} (hδ : δ ≤ 1 / 4096) {s : ℂ} (hre : |s.re - 1 / 2| ≤ δ) (him : |s.im| ≤ T) :
    1 / ((cD : ℝ) * 2 ^ 32) - 56000 * δ ≤ ‖riemannZeta s‖ ∨
      ∃ γ ∈ zset gs, ‖s - rho γ‖ ≤ (cD : ℝ) * ‖riemannZeta s‖ := by
  have him' := abs_le.mp him
  by_cases h0 : 0 ≤ s.im
  · rcases strip_lower_nonneg hcl hcb hcbb hcoarse hlink hgeo hcD hTd hDl hs1 hs2 hgs hδ hre h0
      (by linarith) (by linarith) with h | ⟨γ, hγ, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨γ, mem_zset.mpr (Or.inl hγ), h⟩
  · have hc : |((starRingEnd ℂ) s).re - 1 / 2| ≤ δ := by rwa [Complex.conj_re]
    rcases strip_lower_nonneg hcl hcb hcbb hcoarse hlink hgeo hcD hTd hDl hs1 hs2 hgs hδ hc
      (by rw [Complex.conj_im]; linarith) (by rw [Complex.conj_im]; linarith)
      (by rw [Complex.conj_im]; linarith) with h | ⟨γ, hγ, h⟩
    · left
      rwa [riemannZeta_conj, Complex.norm_conj] at h
    · right
      refine ⟨-γ, mem_zset.mpr (Or.inr (by rwa [neg_neg])), ?_⟩
      rw [riemannZeta_conj, Complex.norm_conj] at h
      have e : (starRingEnd ℂ) s - rho γ = (starRingEnd ℂ) (s - rho (-γ)) := by
        rw [map_sub, rho_neg, Complex.conj_conj]
      rwa [e, Complex.norm_conj] at h

/-! ### Simple zeros: the derivative is not small -/

theorem deriv_lower_of_ball {f : ℂ → ℂ} {f' ρ : ℂ} {ε κ : ℝ} (hd : HasDerivAt f f' ρ)
    (hε : 0 < ε) (h : ∀ z ∈ closedBall ρ ε, ‖z - ρ‖ ≤ κ * ‖f z - f ρ‖) :
    1 ≤ κ * ‖f'‖ := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have ht2 : Tendsto (fun z => κ * ‖slope f ρ z‖) (𝓝[≠] ρ) (𝓝 (κ * ‖f'‖)) :=
    ht.norm.const_mul κ
  apply ge_of_tendsto ht2
  have hev : ∀ᶠ z in 𝓝[≠] ρ, z ∈ closedBall ρ ε :=
    nhdsWithin_le_nhds (closedBall_mem_nhds ρ hε)
  filter_upwards [hev, self_mem_nhdsWithin] with z hz hne
  have hn : 0 < ‖z - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [slope_def_field, norm_div, ← mul_div_assoc, le_div_iff₀ hn, one_mul]
  exact h z hz

theorem deriv_zeta_lower {g : FG} {fps : List FP} {cells : List CP} {cD cM cBbn cBbd : ℕ}
    {cLogs : List (ℕ × ℤ × ℕ)} {cBs : List (ℤ × ℕ)} {start : ℤ × ℕ} {gs : List ℝ}
    (hcl : ∀ x ∈ cLogs, LogValid cD x) (hcb : BernList 2 cBs)
    (hcbb : betaB cM / (cM.factorial : ℝ) ≤ (cBbn : ℝ) / cBbd)
    (hcoarse : ∀ c ∈ cells, coarseChk cD cLogs cBs cBbn cBbd cM c = true)
    (hlink : ∀ c ∈ cells, linkChk g.Td g.Dl (fps.map FP.Tn) (shrinkHoles c) = true)
    (hgeo : ∀ c ∈ cells, geoChk c = true) (hcD : 0 < cD)
    (hTd : 0 < g.Td) (hDl : 0 < g.Dl) (hs1 : start.1 < 0) (hs2 : 0 < start.2)
    (hgs : List.Forall₂ (FineOK g) fps gs)
    (hTe : (g.TTn : ℝ) / g.TTd ≤ ((chainEnd start cells).1 : ℝ) / (chainEnd start cells).2)
    {γ : ℝ} (hγ : γ ∈ gs) : 1 ≤ (cD : ℝ) * ‖deriv riemannZeta (rho γ)‖ := by
  obtain ⟨p, -, hp⟩ := forall₂_mem_right hgs γ hγ
  have hcDr : (0 : ℝ) < cD := by exact_mod_cast hcD
  rcases line_core hcl hcb hcbb hcoarse hlink hgeo hcD hTd hDl hs1 hs2 hgs hp.2.1.le
      (hp.2.2.1.le.trans hTe) with h | ⟨γ', hγ', ctr, rad, hz, h1, h2, hball⟩
  · rw [hp.2.2.2.1, norm_zero] at h
    have : (0 : ℝ) < 1 / ((cD : ℝ) * 2 ^ 32) := by positivity
    linarith
  · have m1 : rho γ ∈ closedBall (rho ctr) rad := by rw [mem_closedBall, dist_rho]; linarith
    have m2 : rho γ' ∈ closedBall (rho ctr) rad := by rw [mem_closedBall, dist_rho]; linarith
    have k := hball _ m1 _ m2
    rw [hp.2.2.2.1, hz, sub_zero, norm_zero, mul_zero, ← dist_eq_norm, dist_rho] at k
    have hγγ : γ = γ' := by
      have := abs_nonneg (γ - γ')
      have : γ - γ' = 0 := abs_eq_zero.mp (le_antisymm k this)
      linarith
    subst hγγ
    have hne : rho γ ≠ 1 := by
      intro h; have := congrArg Complex.re h; rw [rho_re] at this; norm_num at this
    refine deriv_lower_of_ball (differentiableAt_riemannZeta hne).hasDerivAt
      (by norm_num : (0 : ℝ) < 1 / 2048) fun z hz' => ?_
    have mz : z ∈ closedBall (rho ctr) rad := by
      rw [mem_closedBall, dist_eq_norm] at hz' ⊢
      have := norm_sub_le_norm_sub_add_norm_sub z (rho γ) (rho ctr)
      rw [← dist_eq_norm (rho γ), dist_rho] at this
      linarith
    exact hball _ mz _ m1

theorem norm_res_le_of_deriv {γ : ℝ} {κ : ℝ} (hκ : 0 < κ)
    (h : 1 ≤ κ * ‖deriv riemannZeta (rho γ)‖) : ‖res γ‖ ≤ 2 * κ := by
  have hρ : 1 / 2 ≤ ‖rho γ‖ := by
    have := Complex.abs_re_le_norm (rho γ)
    rw [rho_re] at this; norm_num at this ⊢; exact this
  have hd : 0 < ‖deriv riemannZeta (rho γ)‖ := by
    by_contra h0; push_neg at h0
    have : ‖deriv riemannZeta (rho γ)‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [this, mul_zero] at h; norm_num at h
  unfold res
  rw [norm_div, norm_one, norm_mul, div_le_iff₀ (by positivity)]
  nlinarith

end MertensDisproof.MertensLocatedBound
