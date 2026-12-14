import DiskCover.DiskCoverMain

/-!
# The 42 points are distinct

The upper bound `sigmaAtMost41` only needs the image of the point table to have at most 42
elements.  This file records the exact count: the table is injective, so the point set has
exactly 42 elements.
-/

namespace DiskCover

/-- The integer table has no repeated entry. -/
theorem pts_injective : Function.Injective pts := by decide +kernel

/-- The 42 points of the plane are pairwise distinct. -/
theorem P_injective : Function.Injective P := by
  intro i j h
  apply pts_injective
  have hx := congrArg (fun z : E => z 0) h
  have hy := congrArg (fun z : E => z 1) h
  rw [(P_apply _).1, (P_apply _).1] at hx
  rw [(P_apply _).2, (P_apply _).2] at hy
  have xx : (((pts i).1 : ℤ) : ℝ) = (((pts j).1 : ℤ) : ℝ) := by linarith
  have yy : (((pts i).2 : ℤ) : ℝ) = (((pts j).2 : ℤ) : ℝ) := by linarith
  exact Prod.ext (by exact_mod_cast xx) (by exact_mod_cast yy)

/-- The point set has exactly 42 elements. -/
theorem card_points : ((Finset.univ : Finset (Fin 42)).image P).card = 42 := by
  classical
  rw [Finset.card_image_of_injective _ P_injective]
  rfl

end DiskCover
