import SixCell.SixCellFrame
import SixCell.SixCellCount

/-! # From the Gram equation over the reals to the finite count -/
noncomputable section
namespace SixCell
open SixCell.Frame Finset

namespace Coordinates

lemma add_val (a b : Z) : val (plus a b) = val a + val b := by
  simp [val, plus]
  ring

lemma mul_val (a b : Z) : val (times a b) = val a * val b := by
  simp [val, times]
  linear_combination - (a.2 : ℝ) * b.2 * golden

def readQuad (p : P) : Quad := ![val p.1, val p.2.1, val p.2.2.1, val p.2.2.2]

lemma defect_real (p : P) :
    val (defect p) = quadForm (readQuad p) - 2*(2-gold)*(2+3*gold) := by
  simp only [defect, dot, digitSum, add_val, mul_val, quadForm, Fin.sum_univ_four]
  simp [readQuad, val]
  ring

lemma test_of_zero (p : P) (h : val (defect p) = 0) : test p = true := by
  unfold test
  dsimp only
  rw [beq_iff_eq]
  have eq (a b : ℤ) (e : val (a,b) = 0) : a*a + a*b = b*b := by
    change (a : ℝ) + b * gold = 0 at e
    have v : (a:ℝ)*a + a*b = (b:ℝ)*b := by
      linear_combination ((a:ℝ) + b * (1-gold)) * e + (b:ℝ)^2 * golden
    exact_mod_cast v
  exact eq _ _ h

def possible : Finset Quad := (candidates.map readQuad).toFinset

lemma card_possible : possible.card ≤ 120 := by
  exact (List.toFinset_card_le _).trans (by rw [List.length_map, count])

lemma possible_of_equation (t : Quad) (ht : ∀ i, ∃ z ∈ letters, val z = t i)
    (he : quadForm t = 2 * (2-gold) * (2+3*gold)) : t ∈ possible := by
  obtain ⟨a,ha,ea⟩ := ht 0
  obtain ⟨b,hb,eb⟩ := ht 1
  obtain ⟨c,hc,ec⟩ := ht 2
  obtain ⟨d,hd,ed⟩ := ht 3
  have e : readQuad (a,b,c,d) = t := by
    ext i
    fin_cases i <;> simp [readQuad, ea, eb, ec, ed]
  have k : test (a,b,c,d) = true :=
    test_of_zero _ (by rw [defect_real, e, he, sub_self])
  rw [possible, List.mem_toFinset]
  refine List.mem_map.mpr ⟨(a,b,c,d),?_,e⟩
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,
    List.mem_flatMap.mpr ⟨c,hc,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d,hd,rfl⟩,k⟩⟩⟩⟩

end Coordinates
end SixCell
