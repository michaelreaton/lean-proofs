import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card

/-!
# Picture-hanging puzzles: removing a nail at fixed threshold (statements)

Source: T. Verhoeff, *The k-out-of-n picture-hanging puzzle: shorter solutions for
small k and n − k*, arXiv:2605.27617v1, §2 ("The picture-hanging puzzle") and §8,
sixth open question:

> is there a "puncturing" or "shortening" operation — by analogy with coding theory —
> that lowers n at fixed k? … What is missing is an operation that removes a nail while
> preserving the threshold k, turning a k-out-of-(n+1) solution into a k-out-of-n one.

Conventions, all as in §2 of the source (Demaine's convention, not Wästlund's):

* an expression in variables `1, …, n` is an element of the free group on `n` letters;
  here the nails are `Fin n`;
* removing a set `S` of nails sets each of them to `0`, i.e. it applies the
  homomorphism `removeNails S` that sends the nails of `S` to the identity;
* a solution of the k-out-of-n puzzle is an expression `w` with (a) `w ≠ 0`,
  (b) removing any `k` nails reduces `w` to `0`, (c) removing fewer than `k` nails leaves
  `w` nonzero (`IsSolution`);
* the length of an expression is the number of signed letters of its fully reduced form,
  which is Mathlib's `FreeGroup.norm`.

This file only fixes definitions and statements; the proofs are in
`PictureHanging/PictureHangingPuncture.lean`.
-/

namespace PictureHanging

open FreeGroup

/-- Remove the nails of `S` by sending their generators to the group identity, written `1`. -/
def removeNails {α : Type*} [DecidableEq α] (S : Finset α) : FreeGroup α →* FreeGroup α :=
  FreeGroup.lift fun i => if i ∈ S then 1 else FreeGroup.of i

/-- Verhoeff §2: `w` solves the k-out-of-n puzzle on the nail set `α`:
(a) `w` is not the identity; (b) deleting any `k` nails gives the identity; (c) deleting any
set of fewer than `k` nails leaves a nonidentity word. -/
def IsSolution {α : Type*} [DecidableEq α] (k : ℕ) (w : FreeGroup α) : Prop :=
  w ≠ 1 ∧ (∀ S : Finset α, S.card = k → removeNails S w = 1) ∧
    ∀ S : Finset α, S.card < k → removeNails S w ≠ 1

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

/-- The operation: for every discarded nail `z` and every list `L` of `k + 1` distinct
remaining nails, `punctureHom z L` turns every k-out-of-(n+1) solution into a
k-out-of-n solution (`k ≥ 1` is implied by `IsSolution`, `k + 1 ≤ n` by `L`). -/
def PunctureStatement : Prop :=
  ∀ (n k : ℕ) (z : Fin (n + 1)) (L : List (Fin n)), L.Nodup → L.length = k + 1 →
    ∀ w : FreeGroup (Fin (n + 1)), IsSolution k w → IsSolution k (punctureHom z L w)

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

/-- At the endpoint `k = n` no homomorphism at all works: no group homomorphism
`FreeGroup (Fin (n+1)) →* FreeGroup (Fin n)` sends an n-out-of-(n+1) solution to an
n-out-of-n solution. -/
def TopNoHomStatement : Prop :=
  ∀ (n : ℕ) (φ : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin n)) (w : FreeGroup (Fin (n + 1))),
    IsSolution n w → ¬ IsSolution n (φ w)

end PictureHanging
