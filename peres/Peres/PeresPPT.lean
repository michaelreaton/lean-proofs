import Peres.PeresBell

/-!
# No distillation, even with postselection

The output cone allows arbitrary finite sums of product Kraus branches, with
no trace restriction. We take its closure as well. For every output dimension
d the overlap with the canonical maximally entangled state is at most 1/d
after normalization. The inequality is homogeneous so there is no division
by a potentially zero success probability.
-/

noncomputable section
namespace Peres
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {ι κ : Type}

/-- Transpose Bob's indices only. -/
def pt (ρ : Op (ι × κ)) : Op (ι × κ) :=
  Matrix.of fun i j => ρ (i.1, j.2) (j.1, i.2)

/-- n independent copies, grouped Alice first, then Bob. -/
def copies (n : ℕ) (ρ : Op (ι × κ)) : Op ((Fin n → ι) × (Fin n → κ)) :=
  Matrix.of fun i j => ∏ k, ρ (i.1 k, i.2 k) (j.1 k, j.2 k)

theorem copies_psd {ρ : Op (ι × κ)} (h : ρ.PosSemidef) (n : ℕ) :
    (copies n ρ).PosSemidef := by
  induction n with
  | zero =>
    let f : ((Fin 0 → ι) × (Fin 0 → κ)) → Unit := fun _ => ()
    convert (PosSemidef.one (n := Unit) (R := ℂ)).submatrix f using 1
    ext
    simp [copies, f]
  | succ n ih =>
    let f : ((Fin (n+1) → ι) × (Fin (n+1) → κ)) → (ι × κ) × ((Fin n → ι) × (Fin n → κ)) :=
      fun p => ((p.1 0, p.2 0), (fun k => p.1 k.succ), fun k => p.2 k.succ)
    convert (h.kronecker ih).submatrix f using 1
    ext
    simp [copies, f, Fin.prod_univ_succ]

theorem pt_copies (n : ℕ) (ρ : Op (ι × κ)) :
    pt (copies n ρ) = copies n (pt ρ) := rfl

variable [Fintype ι] [Fintype κ] {d : ℕ}

def branch {γ δ : Type} (ρ : Op (ι × κ)) (A : Matrix γ ι ℂ) (B : Matrix δ κ ℂ) :=
  (A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ

theorem pt_branch {γ δ : Type} (ρ : Op (ι × κ)) (A : Matrix γ ι ℂ) (B : Matrix δ κ ℂ) :
    pt (branch ρ A B) = branch (pt ρ) A (B.map star) := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [branch, pt, of_apply, Matrix.mul_apply, conjTranspose_apply,
    kroneckerMap_apply, map_apply, star_mul, star_star, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  ring

def outputs (ρ : Op (ι × κ)) (d : ℕ) : Set (Op (Fin d × Fin d)) :=
  {σ | ∃ (m : ℕ) (A : Fin m → Matrix (Fin d) ι ℂ) (B : Fin m → Matrix (Fin d) κ ℂ),
    σ = ∑ i, branch ρ (A i) (B i)}

theorem output_ppt {ρ : Op (ι × κ)} (h : (pt ρ).PosSemidef)
    {σ : Op (Fin d × Fin d)} (hs : σ ∈ outputs ρ d) : (pt σ).PosSemidef := by
  obtain ⟨m, A, B, rfl⟩ := hs
  have eq : pt (∑ i, branch ρ (A i) (B i)) = ∑ i, pt (branch ρ (A i) (B i)) := by
    ext
    simp [pt, Matrix.sum_apply]
  rw [eq, ← nonneg_iff_posSemidef]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [pt_branch]
  exact (h.mul_mul_conjTranspose_same _).nonneg

/-- d times the overlap with (∑ |ii⟩)/√d. -/
def singletSum (σ : Op (Fin d × Fin d)) : ℝ :=
  ∑ i, ∑ j, (σ (i,i) (j,j)).re

theorem pair_bound {σ : Op (Fin d × Fin d)} (h : (pt σ).PosSemidef) (i j : Fin d) :
    (σ (i,i) (j,j)).re + (σ (j,j) (i,i)).re ≤
      (σ (i,j) (i,j)).re + (σ (j,i) (j,i)).re := by
  have w := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg
    (Pi.single (i,j) 1 - Pi.single (j,i) 1))).1
  simp [star_sub, mulVec_sub, sub_dotProduct, dotProduct_sub, pt] at w
  linarith

theorem ppt_fidelity {σ : Op (Fin d × Fin d)} (h : (pt σ).PosSemidef) :
    singletSum σ ≤ σ.trace.re := by
  have w := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => pair_bound h i j
  simp only [Finset.sum_add_distrib] at w
  rw [Finset.sum_comm (f := fun i j => (σ (j,j) (i,i)).re),
    Finset.sum_comm (f := fun i j => (σ (j,i) (j,i)).re)] at w
  simp only [singletSum, trace, diag_apply, Fintype.sum_prod_type, Complex.re_sum]
  linarith

theorem no_distillation {ρ : Op (ι × κ)} (h : (pt ρ).PosSemidef)
    (n d : ℕ) (σ : Op (Fin d × Fin d)) (hs : σ ∈ closure (outputs (copies n ρ) d)) :
    singletSum σ ≤ σ.trace.re := by
  have hp : (pt (copies n ρ)).PosSemidef := by rw [pt_copies]; exact copies_psd h n
  refine closure_minimal (t := {w : Op (Fin d × Fin d) | singletSum w ≤ w.trace.re})
    (fun _ hw => ppt_fidelity (output_ppt hp hw)) ?_ hs
  apply isClosed_le
  · unfold singletSum
    fun_prop
  · fun_prop

end Peres
