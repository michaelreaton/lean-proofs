import Peres.PeresBell
import Mathlib.Analysis.Convex.Mul

/-! # Finite independent sampling for the amplified Bell game -/

noncomputable section
namespace Peres

structure Law (α : Type) [Fintype α] where
  w : α → ℝ
  nn : ∀ x, 0 ≤ w x
  mass : ∑ x, w x = 1

namespace Law
variable {α β : Type} [Fintype α] [Fintype β] (μ : Law α) (ν : Law β) {n : ℕ}

def E (f : α → ℝ) := ∑ x, μ.w x * f x

theorem mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : μ.E f ≤ μ.E g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.nn i)

theorem cong {f g : α → ℝ} (h : ∀ x, f x = g x) : μ.E f = μ.E g :=
  congrArg μ.E (funext h)

@[simp] theorem const (r : ℝ) : μ.E (fun _ => r) = r := by
  rw [E, ← Finset.sum_mul, μ.mass, one_mul]

theorem add (f g : α → ℝ) : μ.E (fun x => f x + g x) = μ.E f + μ.E g := by
  simp [E, mul_add, Finset.sum_add_distrib]

theorem sub (f g : α → ℝ) : μ.E (fun x => f x - g x) = μ.E f - μ.E g := by
  simp [E, mul_sub, Finset.sum_sub_distrib]

theorem scale (r : ℝ) (f : α → ℝ) : μ.E (fun x => r * f x) = r * μ.E f := by
  simp [E, Finset.mul_sum, mul_left_comm]

theorem comm (f : α → β → ℝ) :
    μ.E (fun x => ν.E (f x)) = ν.E (fun y => μ.E fun x => f x y) := by
  simp only [E, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem jensen (k : ℕ) (f : α → ℝ) (h : ∀ x, 0 ≤ f x) :
    (μ.E f)^k ≤ μ.E (fun x => (f x)^k) :=
  (convexOn_pow (𝕜 := ℝ) k).map_sum_le (p := f) (fun x _ => μ.nn x)
    μ.mass (fun x _ => h x)

def iid (m : ℕ) : Law (Fin m → α) where
  w x := ∏ i, μ.w (x i)
  nn x := Finset.prod_nonneg fun _ _ => μ.nn _
  mass := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin m => α) (fun _ i => μ.w i)]
    simp [μ.mass]

theorem power (k : ℕ) (f : α → ℝ) :
    (μ.E f)^k = (μ.iid k).E (fun x => ∏ i, f (x i)) := by
  have h := Fintype.prod_sum (κ := fun _ : Fin k => α) (fun _ i => μ.w i * f i)
  simpa [E, iid, Finset.prod_mul_distrib] using h

theorem transpose (k n : ℕ) (f : (Fin k → Fin n → α) → ℝ) :
    ((μ.iid n).iid k).E f =
      ((μ.iid k).iid n).E (fun y => f (fun j i => y i j)) := by
  let e : (Fin k → Fin n → α) ≃ (Fin n → Fin k → α) :=
    ⟨fun y i j => y j i, fun y j i => y i j, fun _ => rfl, fun _ => rfl⟩
  apply Fintype.sum_equiv e
  intro x
  simp only [iid, e, Equiv.coe_fn_mk]
  rw [Finset.prod_comm]

theorem factor (f : Fin n → α → ℝ) :
    (μ.iid n).E (fun x => ∏ i, f i (x i)) = ∏ i, μ.E (f i) := by
  simp only [iid, E, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem marginal (i : Fin n) (f : α → ℝ) :
    (μ.iid n).E (fun x => f (x i)) = μ.E f := by
  have h := μ.factor (fun j a => if j = i then f a else 1)
  have e (j : Fin n) : μ.E (fun a => if j = i then f a else 1) =
      if j = i then μ.E f else 1 := by by_cases hj : j = i <;> simp [hj]
  simp_rw [e] at h
  simpa using h

theorem pair (i j : Fin n) (hij : i ≠ j) (f g : α → ℝ) :
    (μ.iid n).E (fun x => f (x i) * g (x j)) = μ.E f * μ.E g := by
  have h := μ.factor (fun k a => (if k = i then f a else 1) * (if k = j then g a else 1))
  have e (k : Fin n) : μ.E (fun a =>
      (if k = i then f a else 1) * (if k = j then g a else 1)) =
      (if k = i then μ.E f else 1) * (if k = j then μ.E g else 1) := by
    by_cases hi : k = i
    · subst k; simp [hij]
    by_cases hj : k = j <;> simp [hi, hj, hij.symm]
  simp_rw [e] at h
  simp only [Finset.prod_mul_distrib] at h
  simpa using h

theorem sumE {ι : Type} [Fintype ι] (f : ι → α → ℝ) :
    μ.E (fun x => ∑ i, f i x) = ∑ i, μ.E (f i) := by
  simp only [E, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem second (f : Fin n → α → ℝ) (h : ∀ i, μ.E (f i) = 0) :
    (μ.iid n).E (fun x => (∑ i, f i (x i))^2) =
      ∑ i, μ.E (fun a => (f i a)^2) := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [sumE]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sumE, Finset.sum_eq_single i]
  · exact μ.marginal i (fun a => f i a * f i a)
  · intro j _ hj
    rw [μ.pair j i hj (f j) (f i), h, zero_mul]
  · simp

theorem variance (f : Fin n → α → ℝ) {C : ℝ} (hf : ∀ i a, |f i a| ≤ C) :
    (μ.iid n).E (fun x => (∑ i, (f i (x i) - μ.E (f i)))^2) ≤ n * C^2 := by
  rw [μ.second (fun i a => f i a - μ.E (f i)) (by intro i; rw [sub, const, sub_self])]
  calc
    _ ≤ ∑ _ : Fin n, C^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hb : μ.E (fun a => (f i a)^2) ≤ C^2 := by
        rw [← μ.const (C^2)]
        exact μ.mono fun a => sq_le_sq' (abs_le.mp (hf i a)).1 (abs_le.mp (hf i a)).2
      have he (a) : (f i a - μ.E (f i))^2 =
          (f i a)^2 - (2 * μ.E (f i)) * f i a + (μ.E (f i))^2 := by ring
      simp_rw [he]
      rw [add, sub, scale, const]
      nlinarith
    _ = _ := by simp

end Law
end Peres
