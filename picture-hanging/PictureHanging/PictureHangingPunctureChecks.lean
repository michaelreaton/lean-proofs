import PictureHanging.PictureHangingPuncture
import Mathlib.Data.Fintype.Powerset

/-!
# Picture hanging, puncturing: fidelity checks against the source's printed words

Kernel evaluations (`decide +kernel`) on the two optimal 2-out-of-4 words printed in
Verhoeff, arXiv:2605.27617v1, §6, and on the control showing that the squares in
`punctureHom` are needed.  On `w1` the length bound of `question6` holds with equality
(`4 · 36 = 9 · 16`).
-/

namespace PictureHanging.Checks

open PictureHanging FreeGroup

/-- Verhoeff §6: w₁ = 1+2−1−2+3+4+2+1−4−3+4+3−2−1−3−4 (nails 1..4 as 0..3). -/
def w1 : FreeGroup (Fin 4) := FreeGroup.mk
  [(0,true),(1,true),(0,false),(1,false),(2,true),(3,true),(1,true),(0,true),
   (3,false),(2,false),(3,true),(2,true),(1,false),(0,false),(2,false),(3,false)]
/-- Verhoeff §6: w₂ = 1+2−1+3−2+4+2+1−4−3+4−2+3−1−3−4. -/
def w2 : FreeGroup (Fin 4) := FreeGroup.mk
  [(0,true),(1,true),(0,false),(2,true),(1,false),(3,true),(1,true),(0,true),
   (3,false),(2,false),(3,true),(1,false),(2,true),(0,false),(2,false),(3,false)]
example : IsSolution 2 w1 := by unfold IsSolution; decide +kernel
example : IsSolution 2 w2 := by unfold IsSolution; decide +kernel
example : norm w1 = 16 ∧ norm w2 = 16 := by decide +kernel
-- the operation on a printed word (bound: 4 · 36 ≤ 9 · 16, with equality): discard nail 4, list nails 1,2,3
example : norm (punctureHom 3 [0, 1, 2] w1) = 36 := by decide +kernel
example : IsSolution 2 (punctureHom 3 [0, 1, 2] w1) := by unfold IsSolution; decide +kernel
-- control: without the squares the operation breaks on [[a,b],[z,b]] (1-of-3)
def cm {β : Type} (a b : FreeGroup β) : FreeGroup β := a * b * a⁻¹ * b⁻¹
def c1 : FreeGroup (Fin 3) := cm (cm (of 0) (of 1)) (cm (of 2) (of 1))
example : IsSolution 1 c1 := by unfold IsSolution; decide +kernel
example : ¬ IsSolution 1 (FreeGroup.lift (fun j : Fin 3 =>
    if h : j = 2 then of (0 : Fin 2) * of 1 else of (⟨j.val, by omega⟩ : Fin 2)) c1) := by
  unfold IsSolution; decide +kernel
example : IsSolution 1 (punctureHom 2 [0, 1] c1) := by unfold IsSolution; decide +kernel

end PictureHanging.Checks

#print axioms PictureHanging.puncture_statement
#print axioms PictureHanging.question6
#print axioms PictureHanging.top_no_hom
#print axioms PictureHanging.reflect
