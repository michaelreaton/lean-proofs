import SixCell.SixCellData

/-!
# Coordinates from a tetrahedral face of the 600-cell
-/

noncomputable section
namespace SixCell
open Finset
abbrev Quad := Fin 4 → ℝ

def Frame (u : Fin 4 → V) : Prop :=
  ∀ i j, 2 * inner ℝ (u i) (u j) = if i = j then 2 else gold

namespace Frame

def signature (u : Fin 4 → V) : V →ₗ[ℝ] Quad where
  toFun x i := 2 * inner ℝ (u i) x
  map_add' x y := by ext i; simp [inner_add_right, mul_add]
  map_smul' c x := by ext i; simp [real_inner_smul_right]; ring

lemma entry (u : Fin 4 → V) (x : V) (i : Fin 4) :
    signature u x i = 2 * inner ℝ (u i) x := rfl

variable {u : Fin 4 → V} (hu : Frame u)
include hu

lemma image_sum (t : Quad) (i : Fin 4) :
    signature u (∑ j, t j • u j) i = (2 - gold) * t i + gold * ∑ j, t j := by
  rw [entry, inner_sum, mul_sum]
  have e (j : Fin 4) :
      2 * inner ℝ (u i) (t j • u j) =
        (if i = j then (2-gold) * t i else 0) + gold * t j := by
    rw [real_inner_smul_right, mul_left_comm, hu]
    by_cases h : i = j <;> simp [h] <;> ring
  simp only [e, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum]

def weights (t : Quad) (i : Fin 4) :=
  ((2+3*gold)*t i - gold * ∑ j, t j) / ((2-gold)*(2+3*gold))

lemma represent (t : Quad) : signature u (∑ j, weights t j • u j) = t := by
  ext i
  rw [hu.image_sum]
  simp only [weights, ← sum_div, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have a : 2-gold ≠ 0 := by linarith [gold_bounds.2]
  have b : 2+3*gold ≠ 0 := by linarith [gold_bounds.1]
  push_cast
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff (mul_ne_zero a b)]
  ring

lemma bijective : Function.Bijective (signature u) := by
  have s : Function.Surjective (signature u) := fun t => ⟨_,hu.represent t⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_euclideanSpace, Module.finrank_pi])).mpr s, s⟩

def quadForm (t : Quad) :=
  (2+3*gold)*(∑ i, t i ^ 2) - gold*(∑ i, t i)^2

lemma form_norm (x : V) : quadForm (signature u x) =
    2 * (2-gold) * (2+3*gold) * ‖x‖^2 := by
  let t := signature u x
  have e : ∑ j, weights t j • u j = x := hu.bijective.1 (hu.represent t)
  have eq : (∑ j, weights t j * t j) = 2 * ‖x‖^2 := by
    calc
      _ = 2 * inner ℝ (∑ j, weights t j • u j) x := by
        rw [sum_inner, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_left, show t j = _ from entry u x j]
        ring
      _ = _ := by rw [e, real_inner_self_eq_norm_sq]
  have a : 2-gold ≠ 0 := by linarith [gold_bounds.2]
  have b : 2+3*gold ≠ 0 := by linarith [gold_bounds.1]
  have h (j : Fin 4) : weights t j * t j =
      ((2+3*gold)*t j ^ 2 - (gold * ∑ i, t i) * t j) / ((2-gold)*(2+3*gold)) := by
    unfold weights
    ring
  simp only [h, ← sum_div, sum_sub_distrib, ← mul_sum] at eq
  rw [div_eq_iff (mul_ne_zero a b)] at eq
  change quadForm t = _
  unfold quadForm
  linarith

lemma match_frame {v : Fin 4 → V} (hv : Frame v) :
    ∃ L : V ≃ₗᵢ[ℝ] V, ∀ x, signature v (L x) = signature u x := by
  let e := LinearEquiv.ofBijective (signature u) hu.bijective
  let d := LinearEquiv.ofBijective (signature v) hv.bijective
  let L := e.trans d.symm
  have he (x) : signature v (L x) = signature u x := d.apply_symm_apply (e x)
  have hn (x) : ‖L x‖ = ‖x‖ := by
    have h := hv.form_norm (L x)
    rw [he, hu.form_norm] at h
    have a : 0 < 2 * (2-gold) * (2+3*gold) :=
      mul_pos (mul_pos (by norm_num) (by linarith [gold_bounds.2])) (by linarith [gold_bounds.1])
    have h2 := mul_left_cancel₀ a.ne' h
    nlinarith [norm_nonneg x, norm_nonneg (L x)]
  exact ⟨⟨L,hn⟩, he⟩

end Frame
end SixCell
