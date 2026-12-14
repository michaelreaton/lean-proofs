import BoundedInfluence.BoundedInfluenceRotation

/-!
# Main theorem: nineteen agents whose opinions approach no periodic trajectory

Witness: radii `r19 Tstar` (the radius of D is `1 - H Tstar`, all others rational) and the
initial vector `cfg xstar (H xstar)`, which takes four values. Agent 13 (in V) is high
(`> 412/1000`) exactly at offsets 1, 2, 3 of each block and low (`< 399/1000`) otherwise; block
starts are exactly the rising edges and satisfy `bstart k = 34 k - ⌊k α⌋`. If some `p ≥ 1` had
eventually `|y(n + p) − y(n)| ≤ 1/100`, the rising edges would be eventually `p`-periodic, the
block starts would satisfy `bstart (k + d) = bstart k + p` for large `k`, and `α` would be
rational.
-/

namespace BoundedInfluence

open Filter Topology Finset

/-- The witness radii and initial opinions. -/
noncomputable def rstar : Fin 19 → ℝ := r19 Tstar
noncomputable def ustar : Fin 19 → ℝ := cfg xstar (H xstar)

/-- Opinion of agent 13 (group V). -/
noncomputable def yv (n : ℕ) : ℝ := traj rstar ustar n 13

theorem yv_eq (n : ℕ) : yv n = ((phys Tstar)^[n] (xstar, H xstar)).2 := by
  unfold yv rstar ustar; rw [traj_eq entry_star, cfg_13]

/-- Block starts and lengths of the witness. -/
noncomputable def bs (k : ℕ) : ℕ := bstart Tstar xstar k
noncomputable def bl (k : ℕ) : ℕ := blen Tstar (sec Tstar xstar k)

theorem bs_succ (k : ℕ) : bs (k + 1) = bs k + bl k := rfl

theorem bl_bounds (k : ℕ) : 33 ≤ bl k ∧ bl k ≤ 34 := blen_bounds _ _

theorem bs_strictMono : StrictMono bs :=
  strictMono_nat_of_lt_succ (fun k => by rw [bs_succ]; have := bl_bounds k; omega)

/-- High observation. -/
def High (n : ℕ) : Prop := 412 / 1000 < yv n

theorem y_block (k o : ℕ) (ho : o < bl k) :
    (1 ≤ o ∧ o ≤ 3 → 412 / 1000 < yv (bs k + o)) ∧
    (¬ (1 ≤ o ∧ o ≤ 3) → yv (bs k + o) < 399 / 1000) := by
  rw [yv_eq]
  obtain ⟨-, a, b⟩ := state_facts entry_star k o ho
  exact ⟨a, b⟩

theorem high_iff (k o : ℕ) (ho : o < bl k) : High (bs k + o) ↔ 1 ≤ o ∧ o ≤ 3 := by
  obtain ⟨a, b⟩ := y_block k o ho
  unfold High
  constructor
  · intro h; by_contra hc; have := b hc; linarith
  · exact a

theorem high_or_low (n : ℕ) : 412 / 1000 < yv n ∨ yv n < 399 / 1000 := by
  obtain ⟨k, o, ho, rfl⟩ := decompose (T := Tstar) (x₀ := xstar) n
  obtain ⟨a, b⟩ := y_block k o ho
  by_cases h : 1 ≤ o ∧ o ≤ 3
  · exact Or.inl (a h)
  · exact Or.inr (b h)

/-- Block starts are exactly the rising edges of the observation. -/
theorem start_iff (n : ℕ) : (∃ k, n = bs k) ↔ (¬ High n ∧ High (n + 1)) := by
  constructor
  · rintro ⟨k, rfl⟩
    have := bl_bounds k
    have h0 := high_iff k 0 (by omega)
    have h1 := high_iff k 1 (by omega)
    simp only [add_zero] at h0
    exact ⟨fun h => by have := h0.1 h; omega, h1.2 ⟨le_rfl, by norm_num⟩⟩
  · rintro ⟨hn, hn1⟩
    obtain ⟨k, o, ho, rfl⟩ := decompose (T := Tstar) (x₀ := xstar) n
    change o < bl k at ho
    change ∃ k', bs k + o = bs k'
    change ¬ High (bs k + o) at hn
    change High (bs k + o + 1) at hn1
    have hlo : ¬ (1 ≤ o ∧ o ≤ 3) := fun h => hn ((high_iff k o ho).2 h)
    by_cases h1 : o + 1 < bl k
    · have := (high_iff k (o + 1) h1).1 (by rw [← add_assoc]; exact hn1)
      exact ⟨k, by omega⟩
    · have he : bs k + o + 1 = bs (k + 1) + 0 := by rw [bs_succ]; omega
      have := bl_bounds (k + 1)
      have := (high_iff (k + 1) 0 (by omega)).1 (by rw [← he]; exact hn1)
      omega

/-! ## Block starts and the floor of `k α` -/

theorem floor_succ (k : ℕ) :
    ⌊((k : ℝ) + 1) * alpha⌋ = ⌊(k : ℝ) * alpha⌋ + (if phase k < 1 - alpha then 0 else 1) := by
  have hf := Int.fract_add_floor ((k : ℝ) * alpha)
  have h0 := Int.fract_nonneg ((k : ℝ) * alpha)
  have h1 := Int.fract_lt_one ((k : ℝ) * alpha)
  have ha := alpha_bounds
  unfold phase
  rw [Int.floor_eq_iff]
  split_ifs with h
  · push_cast; constructor <;> nlinarith
  · push_cast; push Not at h; constructor <;> nlinarith

theorem bs_formula (k : ℕ) : (bs k : ℤ) = 34 * k - ⌊(k : ℝ) * alpha⌋ := by
  induction k with
  | zero => simp [bs, bstart]
  | succ k ih =>
    rw [bs_succ]
    push_cast
    rw [floor_succ, ih]
    have := (sec_phase k).2
    unfold bl
    rw [this]
    split_ifs <;> push_cast <;> ring

/-! ## The rising-edge argument -/

theorem no_eventual_period (p : ℕ) (hp : 1 ≤ p) (m : ℕ)
    (h : ∀ n, m ≤ n → |yv (n + p) - yv n| ≤ 1 / 100) : False := by
  -- the observation is eventually `p`-periodic
  have hH : ∀ n, m ≤ n → (High (n + p) ↔ High n) := by
    intro n hn
    have hb := h n hn
    rw [abs_le] at hb
    unfold High
    rcases high_or_low n with a | a <;> rcases high_or_low (n + p) with b | b <;>
      constructor <;> intro <;> linarith
  -- and so are the rising edges
  have hS : ∀ n, m ≤ n → ((∃ k, n + p = bs k) ↔ (∃ k, n = bs k)) := by
    intro n hn
    rw [start_iff, start_iff, show n + p + 1 = (n + 1) + p by ring, hH n hn, hH (n + 1) (by omega)]
  have hge : ∀ k, k ≤ bs k := fun k => bs_strictMono.id_le k
  have hlt := fun a b => (bs_strictMono.lt_iff_lt (a := a) (b := b))
  -- translation by `p` shifts block indices by a constant `d`
  obtain ⟨d', hd'⟩ := (hS (bs m) (hge m)).2 ⟨m, rfl⟩
  have hmd : m < d' := (hlt m d').1 (by omega)
  set d := d' - m with hd
  have shift : ∀ i, bs (m + i + d) = bs (m + i) + p := by
    intro i
    induction i with
    | zero => rw [add_zero, show m + d = d' by omega]; omega
    | succ i ih =>
      set a := m + i
      have ha : m ≤ bs (a + 1) := le_trans (by omega) (hge _)
      obtain ⟨j, hj⟩ := (hS (bs (a + 1)) ha).2 ⟨a + 1, rfl⟩
      have hj1 : a + d < j := (hlt _ _).1 (by have := (hlt a (a + 1)).2 (by omega); omega)
      have up : bs (a + d + 1) ≤ bs (a + 1) + p := by
        rw [hj]; exact bs_strictMono.monotone (by omega)
      have hgt : bs a + p < bs (a + d + 1) := by
        rw [← ih]; exact (hlt _ _).2 (by omega)
      obtain ⟨j', hj'⟩ := (hS (bs (a + d + 1) - p) (by have := hge a; omega)).1
        ⟨a + d + 1, by omega⟩
      have hj'1 : a < j' := (hlt _ _).1 (by omega)
      have low : bs (a + 1) ≤ bs (a + d + 1) - p := by
        rw [hj']; exact bs_strictMono.monotone (by omega)
      rw [show m + (i + 1) + d = a + d + 1 by omega, show m + (i + 1) = a + 1 by omega]
      omega
  -- hence a constant floor increment
  set s : ℤ := 34 * d - p
  have hfl : ∀ i, ⌊((m + i + d : ℕ) : ℝ) * alpha⌋ = ⌊((m + i : ℕ) : ℝ) * alpha⌋ + s := by
    intro i
    have e1 := bs_formula (m + i + d)
    have e2 := bs_formula (m + i)
    rw [shift i] at e1
    push_cast at e1 e2 ⊢
    linarith
  have hit : ∀ j : ℕ, ⌊((m + j * d : ℕ) : ℝ) * alpha⌋ = ⌊((m : ℕ) : ℝ) * alpha⌋ + j * s := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hfl (j * d)
      rw [show m + (j + 1) * d = m + j * d + d by ring, this, ih]
      push_cast; ring
  -- bounded multiples force `d α = s`
  have hbd : ∀ j : ℕ, |(j : ℝ) * (d * alpha - s)| < 1 := by
    intro j
    have a1 := Int.floor_le (((m + j * d : ℕ) : ℝ) * alpha)
    have a2 := Int.lt_floor_add_one (((m + j * d : ℕ) : ℝ) * alpha)
    have b1 := Int.floor_le (((m : ℕ) : ℝ) * alpha)
    have b2 := Int.lt_floor_add_one (((m : ℕ) : ℝ) * alpha)
    rw [hit j] at a1 a2
    push_cast at a1 a2 b1 b2
    rw [abs_lt]
    constructor <;> nlinarith
  have hzero : (d : ℝ) * alpha - s = 0 := by
    by_contra hne
    have hpos : 0 < |(d : ℝ) * alpha - s| := abs_pos.2 hne
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / |(d : ℝ) * alpha - s|)
    have := hbd j
    rw [abs_mul, Nat.abs_cast] at this
    rw [div_lt_iff₀ hpos] at hj
    linarith
  have hd0 : (d : ℤ) ≠ 0 := by omega
  apply alpha_irrational s d hd0
  have hd0' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  push_cast
  field_simp
  linarith

/-- **Main theorem**, for the explicit witness. -/
theorem witness_strong (p : ℕ) (hp : 1 ≤ p) (m : ℕ) :
    ∃ n, m ≤ n ∧ 1 / 100 < |traj rstar ustar (n + p) 13 - traj rstar ustar n 13| := by
  by_contra h
  push Not at h
  exact no_eventual_period p hp m h

theorem rstar_pos (j : Fin 19) : 0 < rstar j :=
  r19_pos (H_T_bounds entry_star.hT1 entry_star.hT2).2 j

theorem main : MainStatement :=
  ⟨rstar, ustar, rstar_pos, 13, witness_strong⟩

/-! ## Corollaries, for any trajectory with the strong property -/

section Corollaries

variable {N : ℕ} (x : ℕ → Fin N → ℝ) (i : Fin N)
  (hx : ∀ p : ℕ, 1 ≤ p → ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ 1 / 100 < |x (n + p) i - x n i|)
include hx

theorem not_tendsto_of_strong : ¬ ∃ L, Tendsto x atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hi : Tendsto (fun n => x n i) atTop (𝓝 (L i)) := tendsto_pi_nhds.1 hL i
  have h1 : Tendsto (fun n => x (n + 1) i - x n i) atTop (𝓝 0) := by
    have := (hi.comp (tendsto_add_atTop_nat 1)).sub hi
    simpa using this
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.1 h1) (1 / 100) (by norm_num)
  obtain ⟨n, hn, hgt⟩ := hx 1 le_rfl m
  have := hm n hn
  rw [Real.dist_eq, sub_zero] at this
  linarith

theorem not_eventually_periodic_of_strong :
    ¬ ∃ p : ℕ, 1 ≤ p ∧ ∃ m : ℕ, ∀ n : ℕ, m ≤ n → x (n + p) = x n := by
  rintro ⟨p, hp, m, hm⟩
  obtain ⟨n, hn, hgt⟩ := hx p hp m
  rw [hm n hn, sub_self, abs_zero] at hgt
  linarith

theorem no_asymptotic_period_of_strong (y : ℕ → Fin N → ℝ)
    (hy : ∃ p : ℕ, 1 ≤ p ∧ ∀ n : ℕ, y (n + p) = y n) :
    ¬ Tendsto (fun n => x n - y n) atTop (𝓝 0) := by
  intro h
  obtain ⟨p, hp, hyp⟩ := hy
  have hi : Tendsto (fun n => x n i - y n i) atTop (𝓝 0) := by
    simpa using tendsto_pi_nhds.1 h i
  have h2 : Tendsto (fun n => (x (n + p) i - y (n + p) i) - (x n i - y n i)) atTop (𝓝 0) := by
    simpa using (hi.comp (tendsto_add_atTop_nat p)).sub hi
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.1 h2) (1 / 100) (by norm_num)
  obtain ⟨n, hn, hgt⟩ := hx p hp m
  have := hm n hn
  rw [Real.dist_eq, sub_zero, hyp n] at this
  have e : x (n + p) i - y n i - (x n i - y n i) = x (n + p) i - x n i := by ring
  rw [e] at this
  linarith

end Corollaries

theorem four_opinions (t : ℕ) : (univ.image (traj rstar ustar t)).card = 4 := by
  unfold rstar ustar; rw [traj_eq entry_star]; exact card_image_cfg (box_all entry_star t)

theorem nonConvergent : NonConvergentStatement :=
  ⟨rstar, ustar, rstar_pos, not_tendsto_of_strong _ 13 witness_strong⟩

theorem notEventuallyPeriodic : NotEventuallyPeriodicStatement :=
  ⟨rstar, ustar, rstar_pos, not_eventually_periodic_of_strong _ 13 witness_strong⟩

theorem noAsymptoticPeriod : NoAsymptoticPeriodStatement :=
  ⟨rstar, ustar, rstar_pos, no_asymptotic_period_of_strong _ 13 witness_strong⟩

theorem combined : CombinedStatement :=
  ⟨rstar, ustar, rstar_pos, four_opinions, ⟨13, witness_strong⟩,
    not_tendsto_of_strong _ 13 witness_strong,
    not_eventually_periodic_of_strong _ 13 witness_strong,
    no_asymptotic_period_of_strong _ 13 witness_strong⟩

end BoundedInfluence
