import Peres.PeresExact
import Peres.PeresPPT

/-! # From the rational certificate to the complex Born rule -/

noncomputable section
namespace Peres
open Matrix Exact
open scoped Kronecker ComplexOrder

variable {ι κ : Type}

def liftQ (M : Matrix ι κ ℚ) := M.map (Rat.castHom ℂ)

theorem lift_mul {ν : Type} [Fintype κ] (A : Matrix ι κ ℚ) (B : Matrix κ ν ℚ) :
    liftQ (A * B) = liftQ A * liftQ B := Matrix.map_mul

theorem lift_transpose (A : Matrix ι κ ℚ) : liftQ Aᵀ = (liftQ A)ᴴ := by
  ext
  simp [liftQ]

theorem lift_trace [Fintype ι] (A : Matrix ι ι ℚ) : (liftQ A).trace = (A.trace : ℂ) := by
  simp [liftQ, trace]

theorem lift_one [DecidableEq ι] : liftQ (1 : Matrix ι ι ℚ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem lift_tensor (A B : Matrix Q Q ℚ) :
    liftQ (A ⊗ₖ B) = liftQ A ⊗ₖ liftQ B := by
  ext
  simp [liftQ]

theorem lift_effect (M : Matrix Q Q ℚ) (h : M * Mᵀ = M) : Effect (liftQ M) := by
  have e := congrArg liftQ h
  rw [lift_mul, lift_transpose] at e
  have hs : (liftQ M)ᴴ = liftQ M := by
    calc
      _ = (liftQ M * (liftQ M)ᴴ)ᴴ := congrArg Matrix.conjTranspose e.symm
      _ = _ := by rw [conjTranspose_mul, conjTranspose_conjTranspose, e]
  constructor
  · exact e ▸ posSemidef_self_mul_conjTranspose (liftQ M)
  · have u : (1 - liftQ M) * (1 - liftQ M)ᴴ = 1 - liftQ M := by
      rw [conjTranspose_sub, conjTranspose_one, sub_mul, one_mul, mul_sub, e, mul_one, hs]
      abel
    exact u ▸ posSemidef_self_mul_conjTranspose (1 - liftQ M)

theorem witness_density : Density (liftQ R) := by
  constructor
  · unfold R
    rw [lift_mul, lift_mul, lift_transpose]
    apply PosSemidef.mul_mul_conjTranspose_same
    have e : liftQ (diagonal weights) = diagonal (fun i => (weights i : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [liftQ, hij]
    rw [e, posSemidef_diagonal_iff]
    intro i
    simp [Complex.nonneg_iff, weights_nn]
  · rw [lift_trace, trace_R, Rat.cast_one]

theorem witness_pt : pt (liftQ R) = liftQ R := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  exact congrArg (Rat.castHom ℂ) (invariant i j k l)

def alice (i : Q) : Op Q := liftQ (X i)
def bob (i : Q) : Op Q := liftQ (Z i)
def yes : Op Q := liftQ U

theorem witness_tests : Tests alice bob yes := by
  refine ⟨fun i => lift_effect _ (test_X i), fun i => (lift_effect _ (test_Z i)).1,
    ?_, lift_effect _ test_U⟩
  let f : Matrix Q Q ℚ →+* Op Q := (Rat.castHom ℂ).mapMatrix
  change ∑ i, f (Z i) = 1
  rw [← map_sum, complete, map_one]

theorem lift_prob (M N : Matrix Q Q ℚ) :
    born (liftQ R) (liftQ M ⊗ₖ liftQ N) = (prob M N : ℝ) := by
  rw [born, ← lift_tensor, ← lift_mul, lift_trace, Complex.ratCast_re]
  rfl

theorem witness_score :
    (265264339939 : ℝ) / 10^15 < score (experiment alice bob yes (liftQ R)) := by
  have h : score (experiment alice bob yes (liftQ R)) = (value : ℝ) := by
    change (∑ i, (born (liftQ R) (liftQ (X i) ⊗ₖ liftQ U) -
      born (liftQ R) (liftQ (X i) ⊗ₖ liftQ (Z i)))) -
        2 * born (liftQ R) ((1 : Op Q) ⊗ₖ liftQ U) = _
    rw [← lift_one]
    simp only [lift_prob, value, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_ofNat]
  rw [h]
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] using
    (Rat.cast_lt (K := ℝ)).mpr violation

end Peres
