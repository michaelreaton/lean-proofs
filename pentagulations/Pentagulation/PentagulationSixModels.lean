import Pentagulation.PentagulationSixCap30
import Pentagulation.PentagulationSixCap31
import Pentagulation.PentagulationSixCap40
import Pentagulation.PentagulationSixCap41
import Pentagulation.PentagulationSixCap50
import Pentagulation.PentagulationSixCap51

/-!
# Six pairwise non-isomorphic minimum pentagulations for every `n ≥ 19`

`model n hn i` is the minimum pentagulation of the `n`-gon with the cap pair
number `i`, in the order C3C3, C3C4, C3C5, C4C4, C4C5, C5C5. Each is a cap
piece, extended by triangular prisms (two strip triangles each), closed by a
second cap piece whose strip has the parity that `n` requires. Every model
has `n + 14` pentagons and is three-connected (`PentMap`).

The six have the six different values of `invariant`
(`model_invariant`), so no two are isomorphic as maps, reflection allowed
(`model_distinct`). Hence at least six classes exist for every `n ≥ 19`, and
the count is exactly six as soon as every minimum map is isomorphic to one of
the models (`exactlySix_of_cover`).
-/

namespace Pentagulation.Six

/-- The six minimum pentagulations of the `n`-gon, `n ≥ 19`. -/
noncomputable def model (n : ℕ) (hn : 19 ≤ n) : Fin 6 → PentMap n (n + 14)
  | 0 => pairMap Cap30.piece Cap30.piece Cap31.piece n (by omega)
  | 1 => pairMap Cap30.piece Cap40.piece Cap41.piece n (by omega)
  | 2 => pairMap Cap30.piece Cap50.piece Cap51.piece n (by omega)
  | 3 => pairMap Cap40.piece Cap40.piece Cap41.piece n (by omega)
  | 4 => pairMap Cap40.piece Cap50.piece Cap51.piece n (by omega)
  | 5 => pairMap Cap50.piece Cap50.piece Cap51.piece n (by omega)

/-- The invariant of each model. -/
def modelValue : Fin 6 → ℕ × ℕ := ![(0, 2), (1, 2), (1, 1), (2, 2), (2, 1), (2, 0)]

theorem model_invariant (n : ℕ) (hn : 19 ≤ n) (i : Fin 6) :
    invariant (model n hn i).map = modelValue i := by
  match i with
  | 0 =>
    show invariant (pairMap Cap30.piece Cap30.piece Cap31.piece n (by omega)).map = _
    rw [pairMap_invariant _ _ _ _ _ Cap30.piece_clean Cap30.piece_clean Cap31.piece_clean
      (Cap31.piece_inv.trans Cap30.piece_inv.symm), Cap30.piece_inv]
    rfl
  | 1 =>
    show invariant (pairMap Cap30.piece Cap40.piece Cap41.piece n (by omega)).map = _
    rw [pairMap_invariant _ _ _ _ _ Cap30.piece_clean Cap40.piece_clean Cap41.piece_clean
      (Cap41.piece_inv.trans Cap40.piece_inv.symm), Cap30.piece_inv, Cap40.piece_inv]
    rfl
  | 2 =>
    show invariant (pairMap Cap30.piece Cap50.piece Cap51.piece n (by omega)).map = _
    rw [pairMap_invariant _ _ _ _ _ Cap30.piece_clean Cap50.piece_clean Cap51.piece_clean
      (Cap51.piece_inv.trans Cap50.piece_inv.symm), Cap30.piece_inv, Cap50.piece_inv]
    rfl
  | 3 =>
    show invariant (pairMap Cap40.piece Cap40.piece Cap41.piece n (by omega)).map = _
    rw [pairMap_invariant _ _ _ _ _ Cap40.piece_clean Cap40.piece_clean Cap41.piece_clean
      (Cap41.piece_inv.trans Cap40.piece_inv.symm), Cap40.piece_inv]
    rfl
  | 4 =>
    show invariant (pairMap Cap40.piece Cap50.piece Cap51.piece n (by omega)).map = _
    rw [pairMap_invariant _ _ _ _ _ Cap40.piece_clean Cap50.piece_clean Cap51.piece_clean
      (Cap51.piece_inv.trans Cap50.piece_inv.symm), Cap40.piece_inv, Cap50.piece_inv]
    rfl
  | 5 =>
    show invariant (pairMap Cap50.piece Cap50.piece Cap51.piece n (by omega)).map = _
    rw [pairMap_invariant _ _ _ _ _ Cap50.piece_clean Cap50.piece_clean Cap51.piece_clean
      (Cap51.piece_inv.trans Cap50.piece_inv.symm), Cap50.piece_inv]
    rfl

theorem modelValue_injective : Function.Injective modelValue := by decide

/-- **Distinctness.** No two of the six models are isomorphic as maps, even
allowing reflection. -/
theorem model_distinct (n : ℕ) (hn : 19 ≤ n) (i j : Fin 6)
    (h : Isomorphic (model n hn i) (model n hn j)) : i = j := by
  have e := h.invariant_eq (by omega)
  rw [model_invariant, model_invariant] at e
  exact modelValue_injective e

/-- **Existence half.** For every `n ≥ 19` there are six pairwise non-isomorphic
minimum pentagulations of the `n`-gon. -/
theorem six_distinct (n : ℕ) (hn : 19 ≤ n) :
    ∃ rep : Fin 6 → PentMap n (n + 14), ∀ i j, Isomorphic (rep i) (rep j) → i = j :=
  ⟨model n hn, model_distinct n hn⟩

/-- The count follows from the covering half. -/
theorem exactlySix_of_cover (n : ℕ) (hn : 19 ≤ n)
    (cover : ∀ A : PentMap n (n + 14), ∃ i, Isomorphic A (model n hn i)) : ExactlySix n :=
  ⟨model n hn, model_distinct n hn, cover⟩

end Pentagulation.Six
