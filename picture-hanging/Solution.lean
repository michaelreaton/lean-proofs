import PictureHanging

/-!
# Removing a nail at fixed threshold in the picture-hanging puzzle: proofs

Each theorem of `Challenge` is proved here from the library `PictureHanging`, which makes the same
definitions and develops the proofs.
-/

namespace PictureHanging.Statement

open FreeGroup in
variable {n : ℕ} in
/-- **Question 6, the operation.**  For `k + 1` distinct listed nails `L` and any discarded
nail `z`, `punctureHom z L` turns every k-out-of-(n+1) solution into a k-out-of-n
solution. -/
theorem puncture_statement : PunctureStatement :=
  _root_.PictureHanging.puncture_statement

open FreeGroup in
variable {n : ℕ} in
/-- **Question 6 with the length bound** `(n+1)|w'| ≤ (n+2k+2)|w|`: every k-out-of-(n+1)
solution `w` with `k ≤ n` yields a k-out-of-n solution `w'` within this bound, the image
of `w` under some `punctureHom z L` when `k < n`. -/
theorem question6 : Question6Statement :=
  _root_.PictureHanging.question6

open FreeGroup in
variable {α : Type*} [DecidableEq α] in
/-- **At `k = n` no homomorphism works:** no group homomorphism sends an n-out-of-(n+1)
solution to an n-out-of-n solution. -/
theorem top_no_hom : TopNoHomStatement :=
  _root_.PictureHanging.top_no_hom

end PictureHanging.Statement
