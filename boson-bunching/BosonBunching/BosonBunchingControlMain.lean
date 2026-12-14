import BosonBunching.BosonBunchingMain
import BosonBunching.BosonBunchingControl
import BosonBunching.BosonBunchingChunkC00
import BosonBunching.BosonBunchingChunkC01
import BosonBunching.BosonBunchingChunkC02
import BosonBunching.BosonBunchingChunkC03
import BosonBunching.BosonBunchingChunkC04
import BosonBunching.BosonBunchingChunkC05
import BosonBunching.BosonBunchingChunkC06
import BosonBunching.BosonBunchingChunkC07
import BosonBunching.BosonBunchingChunkC08
import BosonBunching.BosonBunchingChunkC09
import BosonBunching.BosonBunchingChunkC10
import BosonBunching.BosonBunchingChunkC11
import BosonBunching.BosonBunchingChunkC12
import BosonBunching.BosonBunchingChunkC13
import BosonBunching.BosonBunchingChunkC14
import BosonBunching.BosonBunchingChunkC15
import BosonBunching.BosonBunchingChunkC16
import BosonBunching.BosonBunchingChunkC17
import BosonBunching.BosonBunchingChunkC18
import BosonBunching.BosonBunchingChunkC19
import BosonBunching.BosonBunchingChunkC20
import BosonBunching.BosonBunchingChunkC21
import BosonBunching.BosonBunchingChunkC22
import BosonBunching.BosonBunchingChunkC23
import BosonBunching.BosonBunchingChunkC24
import BosonBunching.BosonBunchingChunkC25
import BosonBunching.BosonBunchingChunkC26
import BosonBunching.BosonBunchingChunkC27
import BosonBunching.BosonBunchingChunkC28
import BosonBunching.BosonBunchingChunkC29
import BosonBunching.BosonBunchingChunkC30
import BosonBunching.BosonBunchingChunkC31

/-!
# Control: merging two of the three groups removes the anomaly

With groups `1` and `2` in the same state `χ₁` (two sets: five photons in `χ₀`, ten in `χ₁`),
the same interferometer and output set give `perm (114 (H ⊙ S)) = 274834688993166556200960`, i.e. the bunching
probability is `≈ 0.61719` times the indistinguishable one (consistent with Appendix B.2 of
arXiv:2601.13792). The other two mergers give the same value (checked outside Lean only).
Same pipeline as `BosonBunchingPermanents`; subtree values in `BosonBunchingChunkC00` … `C31`.
-/

namespace BosonBunching

open Matrix

/-- Subtree table for the control. -/
def tableC : List (List E × E) :=
  [(colC00, valC00),
   (colC01, valC01),
   (colC02, valC02),
   (colC03, valC03),
   (colC04, valC04),
   (colC05, valC05),
   (colC06, valC06),
   (colC07, valC07),
   (colC08, valC08),
   (colC09, valC09),
   (colC10, valC10),
   (colC11, valC11),
   (colC12, valC12),
   (colC13, valC13),
   (colC14, valC14),
   (colC15, valC15),
   (colC16, valC16),
   (colC17, valC17),
   (colC18, valC18),
   (colC19, valC19),
   (colC20, valC20),
   (colC21, valC21),
   (colC22, valC22),
   (colC23, valC23),
   (colC24, valC24),
   (colC25, valC25),
   (colC26, valC26),
   (colC27, valC27),
   (colC28, valC28),
   (colC29, valC29),
   (colC30, valC30),
   (colC31, valC31)]

theorem tableC_spec : ∀ p ∈ tableC, gly restC p.1 = p.2 := by
  simp only [tableC, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨chunkC00, chunkC01, chunkC02, chunkC03, chunkC04, chunkC05, chunkC06, chunkC07, chunkC08, chunkC09, chunkC10, chunkC11, chunkC12, chunkC13, chunkC14, chunkC15, chunkC16, chunkC17, chunkC18, chunkC19, chunkC20, chunkC21, chunkC22, chunkC23, chunkC24, chunkC25, chunkC26, chunkC27, chunkC28, chunkC29, chunkC30, chunkC31⟩

theorem glyC_assembled :
    glyWith (tableLeaf tableC) preC zero15 = (9005783088928081713593057280, 0) ∧
      ∀ c ∈ reach preC zero15, c ∈ tableC.map Prod.fst := by
  decide +kernel

theorem gly_rowsOf_MeC : gly (rowsOf MeC) zero15 = (9005783088928081713593057280, 0) := by
  rw [rowsOf_MeC, ← glyWith_eq (tableLeaf tableC) restC preC zero15
    (fun c hc => tableLeaf_eq tableC restC tableC_spec c (glyC_assembled.2 c hc))]
  exact glyC_assembled.1

theorem permanent_MeC :
    (Matrix.of fun (i j : Fin 15) => toC (MeC i j)).permanent = (274834688993166556200960 : ℂ) := by
  have h := gly_rowsOf MeC
  rw [gly_rowsOf_MeC] at h
  have h2 : toC ((9005783088928081713593057280 : Int), (0 : Int)) = (2 : ℂ) ^ 15 * (274834688993166556200960 : ℂ) := by
    simp only [toC]; push_cast; norm_num
  rw [h2] at h
  exact (mul_left_cancel₀ (pow_ne_zero 15 two_ne_zero) h).symm

/-- Merged assignment: photon `x` carries `χ_(min(⌊x/5⌋,1))` (only `χ₀` and `χ₁` occur). -/
def grpC (x : Fin 15) : Fin 3 := ⟨mgrp x.val, by unfold mgrp; omega⟩

theorem grpC_two_states : ∀ x, grpC x = 0 ∨ grpC x = 1 := by decide

theorem toC_FeC (x y : ℕ) : toC (FeC x y) = 1 + ω ^ (mgrp x + 2 * mgrp y) := by
  simp only [FeC, toC_eAdd, toC_int, toC_wpow]; push_cast; ring

theorem hadamard_control :
    bunchingMatrix le_rfl Uw κw ⊙ distinguishabilityMatrix (fun x => chi (grpC x)) =
      (114 : ℂ)⁻¹ • Matrix.of fun (x y : Fin 15) => toC (MeC x y) := by
  rw [bunchingMatrix_witness]
  ext x y
  simp only [Matrix.hadamard_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    distinguishabilityMatrix, overlap_chi, grpC, MeC, toC_eMul, toC_FeC]
  norm_num
  ring

/-- **Control.** With only two sets the same interferometer bunches *less* than
indistinguishable photons: `P_merged = 274834688993166556200960 / 114^15 < P_identical`. -/
theorem control_merged :
    bunchingProbability le_rfl Uw κw (fun x => chi (grpC x)) =
        (((114 : ℝ)⁻¹ ^ 15 * 274834688993166556200960 : ℝ) : ℂ) ∧
      ((114 : ℝ)⁻¹ ^ 15 * 274834688993166556200960 < (57 : ℝ)⁻¹ ^ 15 * 13589411670045388800) := by
  refine ⟨?_, by norm_num⟩
  rw [bunchingProbability, hadamard_control, Matrix.permanent_smul, permanent_MeC,
    Fintype.card_fin]
  push_cast; ring

end BosonBunching
