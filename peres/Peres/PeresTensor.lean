import Peres.PeresPPT
import Peres.PeresGame

/-! # Product measurements on the grouped tensor power -/

noncomputable section
namespace Peres
open Game Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {n : ℕ} {ι κ α : Type}

def POVM [DecidableEq ι] [Fintype α] (M : α → Op ι) :=
  (∀ a, (M a).PosSemidef) ∧ ∑ a, M a = 1

def tensor (M : Fin n → Op ι) : Op (Vec n ι) :=
  Matrix.of fun i j => ∏ k, M k (i k) (j k)

theorem tensor_psd (M : Fin n → Op ι) (h : ∀ k, (M k).PosSemidef) :
    (tensor M).PosSemidef := by
  induction n with
  | zero =>
    let f : Vec 0 ι → Unit := fun _ => ()
    convert (PosSemidef.one (n := Unit) (R := ℂ)).submatrix f using 1
    ext
    simp [tensor, f]
  | succ n ih =>
    let f : Vec (n+1) ι → ι × Vec n ι := fun x => (x 0, fun k => x k.succ)
    convert ((h 0).kronecker (ih (fun i => M i.succ) (fun i => h i.succ))).submatrix f using 1
    ext
    simp [tensor, f, Fin.prod_univ_succ]

theorem tensor_povm [DecidableEq ι] [Fintype α] (M : Fin n → α → Op ι) (h : ∀ k, POVM (M k)) :
    POVM (fun a : Vec n α => tensor fun i => M i (a i)) := by
  refine ⟨fun a => tensor_psd _ (fun i => (h i).1 _), ?_⟩
  apply Matrix.ext
  intro x y
  simp only [Matrix.sum_apply, tensor, of_apply]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => α) (fun i a => M i a (x i) (y i))]
  simp_rw [← Matrix.sum_apply, fun i => (h i).2, Matrix.one_apply]
  by_cases hxy : x = y
  · simp [hxy]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    rw [ite_eq_right hxy, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]

def zipEquiv (n : ℕ) (ι κ : Type) : Vec n (ι × κ) ≃ Vec n ι × Vec n κ :=
  Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ι) (fun _ => κ)

variable [Fintype ι] [Fintype κ]

theorem copies_trace (ρ : Op (ι × κ)) : (copies n ρ).trace = ρ.trace^n := by
  calc
    _ = ∑ x : Vec n (ι × κ), ∏ i, ρ (x i) (x i) :=
      (Fintype.sum_equiv (zipEquiv n ι κ) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin n => ι × κ) (fun _ a => ρ a a)]
      simp [trace]

theorem copies_density {ρ : Op (ι × κ)} (h : Density ρ) : Density (copies n ρ) :=
  ⟨copies_psd h.1 n, by rw [copies_trace, h.2, one_pow]⟩

theorem trace_tensor (ρ : Op (ι × κ)) (M : Fin n → Op ι) (N : Fin n → Op κ) :
    (copies n ρ * (tensor M ⊗ₖ tensor N)).trace =
      ∏ i, (ρ * (M i ⊗ₖ N i)).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine (Fintype.sum_equiv (zipEquiv n ι κ) _ _ (fun x => ?_)).symm
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (zipEquiv n ι κ) _ _ (fun y => ?_)
  simp [copies, tensor, zipEquiv, Finset.prod_mul_distrib]

theorem born_tensor {ρ : Op (ι × κ)} (h : ρ.PosSemidef)
    (M : Fin n → Op ι) (N : Fin n → Op κ)
    (hm : ∀ i, (M i).PosSemidef) (hn : ∀ i, (N i).PosSemidef) :
    born (copies n ρ) (tensor M ⊗ₖ tensor N) = ∏ i, born ρ (M i ⊗ₖ N i) := by
  have he (i : Fin n) : (ρ * (M i ⊗ₖ N i)).trace = (born ρ (M i ⊗ₖ N i) : ℂ) := by
    apply Complex.ext
    · simp [born]
    · rw [Complex.ofReal_im]
      apply Complex.conj_eq_iff_im.mp
      change star _ = _
      rw [← trace_conjTranspose, conjTranspose_mul, h.isHermitian.eq,
        ((hm i).kronecker (hn i)).isHermitian.eq, trace_mul_comm]
  rw [born, trace_tensor]
  simp_rw [he]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

end Peres
