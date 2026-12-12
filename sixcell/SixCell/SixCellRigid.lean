import SixCell.SixCellClique
import SixCell.SixCellSignatures

/-!
# Rigidity and strict energy minimization

All restricted 120-point configurations exhaust the same set of possible
signatures, in the coordinates of any tetrahedral face. Matching two
frames therefore gives an orthogonal map matching the entire sets.
-/

noncomputable section
namespace SixCell
open Coordinates Finset
open SixCell.Frame

lemma allowed {x : Cloud} (hx : Restricted x) (i j : Idx) :
    ∃ z ∈ letters, Coordinates.val z = ip x i j := by
  by_cases h : i = j
  · subst j
    exact ⟨(2,0), by decide, by simp [ip_self hx.1, Coordinates.val]⟩
  rcases roots (hx.2 i j h) with e|e|e|e|e|e|e|e
  · exact ⟨(-2,0), by decide, by simp [Coordinates.val,e]⟩
  · exact ⟨(0,-1), by decide, by simp [Coordinates.val,e]⟩
  · exact ⟨(-1,1), by decide, by simp [Coordinates.val,e]; ring⟩
  · exact ⟨(-1,0), by decide, by simp [Coordinates.val,e]⟩
  · exact ⟨(1,-1), by decide, by simp [Coordinates.val,e]; ring⟩
  · exact ⟨(0,1), by decide, by simp [Coordinates.val,e]⟩
  · exact ⟨(0,0), by decide, by simp [Coordinates.val,e]⟩
  · exact ⟨(1,0), by decide, by simp [Coordinates.val,e]⟩

lemma image_eq {x : Cloud} (hx : Restricted x) {a : Fin 4 → Idx}
    (hu : Frame (x ∘ a)) :
    univ.image (fun j => signature (x ∘ a) (x j)) = possible := by
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    apply possible_of_equation
    · exact fun i => allowed hx (a i) j
    · rw [hu.form_norm, hx.1.2, one_pow, mul_one]
  · rw [card_image_of_injective (f := fun j => signature (x ∘ a) (x j)) _ (hu.bijective.1.comp hx.1.1), card_univ, Fintype.card_fin]
    exact card_possible

/-- Equality of sets after an ambient orthogonal transformation. -/
def Congruent (x y : Cloud) : Prop :=
  ∃ L : V ≃ₗᵢ[ℝ] V, Set.range (fun i => L (x i)) = Set.range y

theorem rigidity {x y : Cloud} (hx : Restricted x) (hy : Restricted y) :
    Congruent x y := by
  obtain ⟨a, ha⟩ := has_frame hx
  obtain ⟨b, hb⟩ := has_frame hy
  obtain ⟨L,hL⟩ := ha.match_frame hb
  refine ⟨L, ?_⟩
  have eq := (image_eq hx ha).trans (image_eq hy hb).symm
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    have t := mem_image_of_mem (fun j => signature (x ∘ a) (x j)) (mem_univ i)
    rw [eq] at t
    obtain ⟨j,_,hj⟩ := mem_image.mp t
    exact ⟨j,hb.bijective.1 (hj.trans (hL _).symm)⟩
  · rintro ⟨j,rfl⟩
    have t := mem_image_of_mem (fun i => signature (y ∘ b) (y i)) (mem_univ j)
    rw [← eq] at t
    obtain ⟨i,_,hi⟩ := mem_image.mp t
    exact ⟨i,hb.bijective.1 ((hL _).trans hi)⟩

/-- Both minimality and uniqueness for strictly completely monotone
potentials of squared distance. -/
theorem unique_minimum (f : ℝ → ℝ) (hf : Strict f) (x : Cloud) (hx : OnSphere x) :
    energy f vertices ≤ energy f x ∧
      (energy f x = energy f vertices → Congruent vertices x) := by
  have h : CompletelyMonotone f :=
    ⟨hf.1, fun k r hr => ⟨(hf.2 k r hr).1, (hf.2 k r hr).2.le⟩⟩
  exact ⟨universal_optimality.2 f h x hx, fun e =>
    rigidity vertices_restricted (restricted_of_equality hf hx e)⟩

/-- The only configuration attaining the sharp 36-degree bound, up to
an orthogonal transformation, is the regular 600-cell. -/
theorem unique_code (x : Cloud) (hx : OnSphere x)
    (hs : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ Real.cos (Real.pi / 5)) :
    Congruent vertices x := by
  apply rigidity vertices_restricted
  apply restricted_of_separation hx
  intro i j h
  rw [Real.cos_pi_div_five] at hs
  unfold ip gold
  linarith [hs i j h]

#print axioms unique_minimum
#print axioms unique_code

end SixCell
