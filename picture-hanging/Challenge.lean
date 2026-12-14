import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card

/-!
# Removing a nail at fixed threshold in the picture-hanging puzzle: statements

T. Verhoeff, *The k-out-of-n picture-hanging puzzle: shorter solutions for small k and n − k*,
arXiv:2605.27617v1, §8, question 6, asks for an operation that removes a nail while preserving
the threshold `k`, turning a k-out-of-(n+1) solution into a k-out-of-n one.  As in §2 of the
source (Demaine's convention), a winding on the nails `Fin n` is an element of the free group on
them; `removeNails S` sets the nails of `S` to the identity, and `IsSolution k w` says that `w` is
not the identity, that removing any `k` nails reduces it to the identity and that removing fewer
leaves it nontrivial.  The length of a winding is Mathlib's `FreeGroup.norm`, the number of
letters of its reduced form.

`punctureHom z L` discards the nail `z`, renames the others in order, sends `z` to the product of
the listed nails `L` and each listed nail to its square.  `PunctureStatement` says that it turns
every k-out-of-(n+1) solution into a k-out-of-n solution whenever `L` lists `k + 1` distinct
nails.  `Question6Statement` gives a solution with length bound `(n + 1)|w'| ≤ (n + 2k + 2)|w|`
and specifies a substitution image when `k < n`.  At `k = n` the proof chooses the product of the
`n` nails.  `TopNoHomStatement` excludes group homomorphisms at that endpoint.

This file contains the definitions and the statements; the proofs are in `Solution`.
-/

namespace PictureHanging

open FreeGroup in
/-- Remove the nails of `S` by sending their generators to the group identity, written `1`. -/
def removeNails {α : Type*} [DecidableEq α] (S : Finset α) : FreeGroup α →* FreeGroup α :=
  FreeGroup.lift fun i => if i ∈ S then 1 else FreeGroup.of i

open FreeGroup in
/-- Verhoeff §2: `w` solves the k-out-of-n puzzle on the nail set `α`:
(a) `w` is not the identity; (b) deleting any `k` nails gives the identity; (c) deleting any
set of fewer than `k` nails leaves a nonidentity word. -/
def IsSolution {α : Type*} [DecidableEq α] (k : ℕ) (w : FreeGroup α) : Prop :=
  w ≠ 1 ∧ (∀ S : Finset α, S.card = k → removeNails S w = 1) ∧
    ∀ S : Finset α, S.card < k → removeNails S w ≠ 1

open FreeGroup in
/-- The puncturing substitution.  Nail `z` of `Fin (n+1)` is discarded and the other
nails are renamed to `Fin n` in order (`finSuccEquiv' z` sends `z` to `none` and
`z.succAbove i` to `some i`).  Each occurrence of `z` becomes the ordered product of the
listed nails `L` (once each); each listed nail becomes its square; every other nail is
kept.  Inverse letters go to inverses (it is a group homomorphism). -/
def punctureHom {n : ℕ} (z : Fin (n + 1)) (L : List (Fin n)) :
    FreeGroup (Fin (n + 1)) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun j =>
    match finSuccEquiv' z j with
    | none => (L.map FreeGroup.of).prod
    | some i => if i ∈ L then FreeGroup.of i * FreeGroup.of i else FreeGroup.of i

open FreeGroup in
/-- The operation: for every discarded nail `z` and every list `L` of `k + 1` distinct
remaining nails, `punctureHom z L` turns every k-out-of-(n+1) solution into a
k-out-of-n solution (`k ≥ 1` is implied by `IsSolution`, `k + 1 ≤ n` by `L`). -/
def PunctureStatement : Prop :=
  ∀ (n k : ℕ) (z : Fin (n + 1)) (L : List (Fin n)), L.Nodup → L.length = k + 1 →
    ∀ w : FreeGroup (Fin (n + 1)), IsSolution k w → IsSolution k (punctureHom z L w)

open FreeGroup in
/-- Question 6 with a length guarantee in the source's length measure: every
k-out-of-(n+1) solution `w` (`k ≤ n`) yields a k-out-of-n solution `w'` with
`|w'| ≤ (1 + (2k+1)/(n+1)) |w|`; for `k < n` the new solution is the image of `w` under
one of the substitutions `punctureHom z L`.  For `k = n` the proof chooses the ordered product
of the `n` generators. -/
def Question6Statement : Prop :=
  ∀ (n k : ℕ), k ≤ n → ∀ w : FreeGroup (Fin (n + 1)), IsSolution k w →
    ∃ w' : FreeGroup (Fin n), IsSolution k w' ∧
      (n + 1) * norm w' ≤ (n + 2 * k + 2) * norm w ∧
      (k < n → ∃ (z : Fin (n + 1)) (L : List (Fin n)), L.Nodup ∧ L.length = k + 1 ∧
        w' = punctureHom z L w)

open FreeGroup in
/-- At the endpoint `k = n` no homomorphism at all works: no group homomorphism
`FreeGroup (Fin (n+1)) →* FreeGroup (Fin n)` sends an n-out-of-(n+1) solution to an
n-out-of-n solution. -/
def TopNoHomStatement : Prop :=
  ∀ (n : ℕ) (φ : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin n)) (w : FreeGroup (Fin (n + 1))),
    IsSolution n w → ¬ IsSolution n (φ w)

end PictureHanging

namespace PictureHanging.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open FreeGroup in
variable {n : ℕ} in
/-- **Question 6, the operation.**  For `k + 1` distinct listed nails `L` and any discarded
nail `z`, `punctureHom z L` turns every k-out-of-(n+1) solution into a k-out-of-n
solution. -/
theorem puncture_statement : PunctureStatement := by
  sorry

open FreeGroup in
variable {n : ℕ} in
/-- **Question 6 with the length bound** `(n+1)|w'| ≤ (n+2k+2)|w|`: every k-out-of-(n+1)
solution `w` with `k ≤ n` yields a k-out-of-n solution `w'` within this bound, the image
of `w` under some `punctureHom z L` when `k < n`. -/
theorem question6 : Question6Statement := by
  sorry

open FreeGroup in
variable {α : Type*} [DecidableEq α] in
/-- **At `k = n` no homomorphism works:** no group homomorphism sends an n-out-of-(n+1)
solution to an n-out-of-n solution. -/
theorem top_no_hom : TopNoHomStatement := by
  sorry

end PictureHanging.Statement
