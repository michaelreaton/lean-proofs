import BoundedInfluence.BoundedInfluenceStatement

/-!
# Grouped SBI dynamics and the five-group layout of the 19-agent construction

`sbiStep_comp`: if opinions and radii factor through a group map `g`, one SBI step is a weighted
average over groups. The 19 agents are grouped as L (1 agent), C (12), V (3), R (2), D (1);
`step_cfg` computes one step from positions `0, x, y, 1, 1` under explicit box conditions.
-/

namespace BoundedInfluence

open Finset

/-- Number of agents in group `b`. -/
def gw {N K : ℕ} (g : Fin N → Fin K) (b : Fin K) : ℕ := (univ.filter (fun j => g j = b)).card

theorem sum_filter_comp {N K : ℕ} (g : Fin N → Fin K) (Q : Fin K → Prop) [DecidablePred Q]
    (h : Fin K → ℝ) :
    ∑ j ∈ univ.filter (fun j => Q (g j)), h (g j) =
      ∑ b, if Q b then (gw g b : ℝ) * h b else 0 := by
  rw [Finset.sum_filter, ← Finset.sum_fiberwise univ g]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have : ∀ j ∈ univ.filter (fun j => g j = b),
      (if Q (g j) then h (g j) else 0) = (if Q b then h b else 0) := by
    intro j hj
    rw [(Finset.mem_filter.1 hj).2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, gw]
  split_ifs <;> simp [nsmul_eq_mul]

theorem sbiStep_comp {N K : ℕ} (g : Fin N → Fin K) (pos rad : Fin K → ℝ) (i : Fin N) :
    sbiStep (fun j => rad (g j)) (fun j => pos (g j)) i =
      (1 / ∑ b, if |pos b - pos (g i)| ≤ rad b then (gw g b : ℝ) * 1 else 0) *
        ∑ b, if |pos b - pos (g i)| ≤ rad b then (gw g b : ℝ) * pos b else 0 := by
  classical
  unfold sbiStep nbhd
  rw [sum_filter_comp g (fun b => |pos b - pos (g i)| ≤ rad b) pos]
  congr 2
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  rw [show (∑ x ∈ univ.filter (fun j => |pos (g j) - pos (g i)| ≤ rad (g j)), ((1 : ℕ) : ℝ)) =
      ∑ x ∈ univ.filter (fun j => |pos (g j) - pos (g i)| ≤ rad (g j)), (fun _ => (1 : ℝ)) (g x)
      by simp]
  rw [sum_filter_comp g (fun b => |pos b - pos (g i)| ≤ rad b) (fun _ => (1 : ℝ))]

/-- The group of each of the 19 agents: 0 = L, 1–12 = C, 13–15 = V, 16–17 = R, 18 = D. -/
def grp (j : Fin 19) : Fin 5 :=
  if j.val = 0 then 0 else if j.val ≤ 12 then 1 else if j.val ≤ 15 then 2
  else if j.val ≤ 17 then 3 else 4

theorem gw_grp : gw grp 0 = 1 ∧ gw grp 1 = 12 ∧ gw grp 2 = 3 ∧ gw grp 3 = 2 ∧ gw grp 4 = 1 := by
  decide

/-- The section line `y = H x`. -/
noncomputable def H (x : ℝ) : ℝ := (16 * x + 2) / 17

/-- Group positions `L, C, V, R, D`. -/
noncomputable def gpos (x y : ℝ) : Fin 5 → ℝ := ![0, x, y, 1, 1]

/-- Group radii; the radius of D is `1 - H T`. -/
noncomputable def grad (T : ℝ) : Fin 5 → ℝ := ![29/100, 22/125, 1347/10000, 71/100, 1 - H T]

/-- The radii of the 19 agents. -/
noncomputable def r19 (T : ℝ) : Fin 19 → ℝ := fun j => grad T (grp j)

/-- The 19-agent opinion vector with C at `x` and V at `y`. -/
noncomputable def cfg (x y : ℝ) : Fin 19 → ℝ := fun j => gpos x y (grp j)

/-- The box in which every listener relation except the two switches is fixed. -/
def Box (x y : ℝ) : Prop :=
  176/1000 < x ∧ x < 29/100 ∧ 29/100 < y ∧ y < 1 - 1347/10000 ∧ y - x < 176/1000

/-- The physical two-dimensional dynamics of (C, V): V hears D iff `H T ≤ y`, and C hears V iff
`y - x ≤ 1347/10000`. -/
noncomputable def phys (T : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((if 1347/10000 < p.2 - p.1 then 12 * p.1 / 13 else (12 * p.1 + 3 * p.2) / 16),
   (if H T ≤ p.2 then (12 * p.1 + 3 * p.2 + 3) / 18 else (12 * p.1 + 3 * p.2 + 2) / 17))

theorem r19_pos {T : ℝ} (hT1 : H T < 1) (j : Fin 19) : 0 < r19 T j := by
  unfold r19 grad
  generalize grp j = a
  fin_cases a <;> simp <;> linarith

/-- Who hears whom, for receiver group `a` and sender group `b`. -/
theorem hear {T x y : ℝ} (hb : Box x y) (hT : 29/100 ≤ H T) (hT1 : H T ≤ 1) (a b : Fin 5) :
    (|gpos x y b - gpos x y a| ≤ grad T b) ↔
      ![![True, False, False, False, False],
        ![True, True, ¬ (1347/10000 < y - x), False, False],
        ![False, True, True, True, H T ≤ y],
        ![False, False, False, True, True],
        ![False, False, False, True, True]] a b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  fin_cases a <;> fin_cases b <;> simp [gpos, grad, abs_le] <;>
    first
    | (intros; linarith)
    | (constructor <;> intros <;> linarith)
    | (exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩)

/-- One SBI step of the 19-agent layout inside the box is the physical map `phys`. -/
theorem step_cfg {T x y : ℝ} (hb : Box x y) (hT : 29/100 ≤ H T) (hT1 : H T ≤ 1) :
    sbiStep (r19 T) (cfg x y) = cfg (phys T (x, y)).1 (phys T (x, y)).2 := by
  classical
  funext i
  have e := sbiStep_comp grp (gpos x y) (grad T) i
  change sbiStep (fun j => grad T (grp j)) (fun j => gpos x y (grp j)) i = _
  rw [e]
  obtain ⟨g0, g1, g2, g3, g4⟩ := gw_grp
  simp only [Fin.sum_univ_five, hear hb hT hT1, g0, g1, g2, g3, g4]
  unfold cfg
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  generalize grp i = a
  fin_cases a <;> simp [gpos, phys] <;> (try split_ifs) <;> (try (exfalso; linarith)) <;> norm_num <;> field_simp <;> ring

end BoundedInfluence
