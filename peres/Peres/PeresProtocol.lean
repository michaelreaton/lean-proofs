import Peres.PeresPPT

/-!
# Adaptive communication and the maximally entangled target

Each node applies local Kraus matrices with a public branch index. Both
matrices and the continuation can depend on the entire transcript so far.
This permits either party to act alone and communicate its outcome, by
taking identity matrices on the other side. We allow arbitrary product
branches, including trace-increasing ones, arbitrary finite ancillary
dimensions, and omission of failed outcomes. No completeness condition is
needed. We also allow limits of outputs.
-/

noncomputable section
namespace Peres
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

/-- The cone generated recursively by local filters and classical branching.
The starting pair of registers is fixed. The constructors describe an
initial state, another local product operation and pooling branches. -/
inductive Reach {ι κ : Type} (ρ : Op (ι × κ)) :
    {α β : Type} → Op (α × β) → Prop where
  | start : Reach ρ ρ
  | step {α β γ δ : Type} [Fintype α] [Fintype β] {σ : Op (α × β)}
      (prev : Reach ρ σ) (L : Matrix γ α ℂ) (R : Matrix δ β ℂ) :
      Reach ρ ((L ⊗ₖ R) * σ * (L ⊗ₖ R)ᴴ)
  | pool {α β : Type} {m : ℕ} (σ : Fin m → Op (α × β)) (prev : ∀ i, Reach ρ (σ i)) :
      Reach ρ (∑ i, σ i)

variable {ι κ α β : Type} {d : ℕ}

theorem Reach.ppt {ρ : Op (ι × κ)} (h : (pt ρ).PosSemidef)
    {σ : Op (α × β)} (hs : Reach ρ σ) : (pt σ).PosSemidef := by
  induction hs with
  | start => exact h
  | @step α β γ δ _ _ τ _ L R ih =>
    change (pt (branch τ L R)).PosSemidef
    rw [pt_branch]
    exact ih.mul_mul_conjTranspose_same _
  | pool τ _ ih =>
    have e : pt (∑ i, τ i) = ∑ i, pt (τ i) := by ext; simp [pt, Matrix.sum_apply]
    rw [e, ← nonneg_iff_posSemidef]
    exact Finset.sum_nonneg fun i _ => (ih i).nonneg

theorem outputs_reachable [Fintype ι] [Fintype κ] {ρ : Op (ι × κ)}
    {σ : Op (Fin d × Fin d)} (h : σ ∈ outputs ρ d) : Reach ρ σ := by
  obtain ⟨m, A, B, rfl⟩ := h
  exact Reach.pool _ fun i => Reach.step Reach.start (A i) (B i)

/-- The standard unit maximally entangled vector for d > 0. -/
def phi (d : ℕ) (i : Fin d × Fin d) : ℂ :=
  if i.1 = i.2 then (Real.sqrt d : ℂ)⁻¹ else 0

def overlap (σ : Op (Fin d × Fin d)) := (star (phi d) ⬝ᵥ σ *ᵥ phi d).re

theorem phi_unit (hd : 0 < d) : star (phi d) ⬝ᵥ phi d = 1 := by
  have h : (Real.sqrt d : ℂ)^2 = d := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d)
  simp [dotProduct, Fintype.sum_prod_type, phi, inv_pow, ← sq, h, hd.ne']

theorem overlap_eq (σ : Op (Fin d × Fin d)) :
    overlap σ = singletSum σ / d := by
  have h : (Real.sqrt d : ℂ)^2 = d := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d)
  have e (z : ℂ) : (Real.sqrt d : ℂ)⁻¹ * (z * (Real.sqrt d : ℂ)⁻¹) = z / d := by
    rw [div_eq_mul_inv, ← h, ← inv_pow]
    ring
  have u : star (phi d) = phi d := by
    funext p
    by_cases hp : p.1 = p.2 <;> simp [phi, hp]
  have v : star (phi d) ⬝ᵥ σ *ᵥ phi d = ∑ i, ∑ j, σ (i,i) (j,j) / d := by
    rw [u]
    simp [dotProduct, mulVec, Fintype.sum_prod_type, phi]
    simp_rw [Finset.mul_sum, e]
  rw [overlap, v]
  simp only [Complex.re_sum, Complex.div_natCast_re, singletSum, Finset.sum_div]

def attainable (ρ : Op (ι × κ)) (d : ℕ) :=
  closure {σ : Op (Fin d × Fin d) | Reach ρ σ}

theorem no_extraction {ρ : Op (ι × κ)} (h : (pt ρ).PosSemidef)
    (n d : ℕ) (hd : 0 < d) (σ : Op (Fin d × Fin d)) (hs : σ ∈ attainable (copies n ρ) d) :
    overlap σ ≤ σ.trace.re / d := by
  rw [overlap_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_pos.mpr hd).le
  have hp : (pt (copies n ρ)).PosSemidef := by rw [pt_copies]; exact copies_psd h n
  refine closure_minimal (t := {w : Op (Fin d × Fin d) | singletSum w ≤ w.trace.re})
    (fun _ hw => ppt_fidelity (Reach.ppt hp hw)) ?_ hs
  apply isClosed_le
  · unfold singletSum
    fun_prop
  · fun_prop

end Peres
