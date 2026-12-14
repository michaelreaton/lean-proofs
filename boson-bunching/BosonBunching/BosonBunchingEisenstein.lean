/-!
# Eisenstein-integer data and the Glynn recursion (kernel-computable, core Lean only)

Elements `u + v ω` of `ℤ[ω]` (`ω² + ω + 1 = 0`) are pairs `(u, v) : ℤ × ℤ`. `gly rows c` is the
division-free Glynn sign recursion: processing the rows one by one, each row is added to or
subtracted from the running column-sum vector, and the leaves multiply the column sums.
With `c = 0` it equals `2^n · perm` of the matrix whose rows are `rows`
(`BosonBunchingGlynn.gly_eq_permanent`).

The two `15 × 15` matrices of the witness (arXiv:2601.13792, three-set question):
column/row index `x = 5 j + p`, `j ∈ {0,1,2}` the internal-state group, `p` one of the five
pairs `(a_p, b_p) = (3,2), (2,3), (2,1), (1,2), (1,1)`;
* `Ae x y = a_x a_y + b_x b_y ω^(j_y - j_x)` — the spatial Gram matrix `57 · H`;
* `Fe x y = 1 + ω^(j_x - j_y)`                — twice the internal Gram matrix, `2 · S`;
* `Me x y = Ae x y · Fe x y`                  — `114 · (H ⊙ S)`.
-/

namespace BosonBunching

/-- `ℤ[ω]` as pairs: `(u, v) ↦ u + v ω`. -/
abbrev E := Int × Int

def eAdd : E → E → E | (a, b), (c, d) => (a + c, b + d)
def eSub : E → E → E | (a, b), (c, d) => (a - c, b - d)
/-- `(a + b ω)(c + d ω) = (ac - bd) + (ad + bc - bd) ω` using `ω² = -1 - ω`. -/
def eMul : E → E → E | (a, b), (c, d) => (a * c - b * d, a * d + b * c - b * d)

def eProd : List E → E
  | [] => (1, 0)
  | x :: xs => eMul x (eProd xs)

/-- Glynn sign recursion over `ℤ[ω]`. -/
def gly : List (List E) → List E → E
  | [], c => eProd c
  | r :: rs, c => eSub (gly rs (List.zipWith eAdd c r)) (gly rs (List.zipWith eSub c r))

/-- The same recursion with the leaves replaced by `leaf` (used to split the work). -/
def glyWith (leaf : List E → E) : List (List E) → List E → E
  | [], c => leaf c
  | r :: rs, c =>
      eSub (glyWith leaf rs (List.zipWith eAdd c r)) (glyWith leaf rs (List.zipWith eSub c r))

/-- The leaf vectors visited by `glyWith`, in order. -/
def reach : List (List E) → List E → List (List E)
  | [], c => [c]
  | r :: rs, c => reach rs (List.zipWith eAdd c r) ++ reach rs (List.zipWith eSub c r)

/-- Leaf values read from a table of `(vector, value)` pairs. -/
def tableLeaf (T : List (List E × E)) (c : List E) : E :=
  match T.find? (fun p => decide (p.1 = c)) with
  | some p => p.2
  | none => (0, 0)

/-- The five spatial pairs `(a_p, b_p)`. -/
def pairA : Nat → Int
  | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 1 | _ => 1
def pairB : Nat → Int
  | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 2 | _ => 1

/-- `ω^k`. -/
def wpow (k : Nat) : E :=
  match k % 3 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | _ => (-1, -1)

/-- `57 · H`: `a_x a_y + b_x b_y ω^(j_y - j_x)` (`ω^(j_y - j_x) = ω^(j_y + 2 j_x)`). -/
def Ae (x y : Nat) : E :=
  eAdd (pairA (x % 5) * pairA (y % 5), 0)
    (eMul (pairB (x % 5) * pairB (y % 5), 0) (wpow (y / 5 + 2 * (x / 5))))

/-- `2 · S`: `1 + ω^(j_x - j_y)`. -/
def Fe (x y : Nat) : E := eAdd (1, 0) (wpow (x / 5 + 2 * (y / 5)))

/-- `114 · (H ⊙ S)`. -/
def Me (x y : Nat) : E := eMul (Ae x y) (Fe x y)

/-- Rows of a `15 × 15` matrix given by a formula. -/
def rowsOf (f : Nat → Nat → E) : List (List E) :=
  List.ofFn fun (i : Fin 15) => List.ofFn fun (j : Fin 15) => f i j

/-- The zero column-sum vector. -/
def zero15 : List E := List.replicate 15 (0, 0)

/-- First 5 rows of `Ae` (as literals). -/
def preA : List (List E) :=
  [[(13, 0), (12, 0), (8, 0), (7, 0), (5, 0), (9, 4), (6, 6), (6, 2), (3, 4), (3, 2), (5, -4), (0, -6), (4, -2), (-1, -4), (1, -2)],
    [(12, 0), (13, 0), (7, 0), (8, 0), (5, 0), (6, 6), (4, 9), (4, 3), (2, 6), (2, 3), (0, -6), (-5, -9), (1, -3), (-4, -6), (-1, -3)],
    [(8, 0), (7, 0), (5, 0), (4, 0), (3, 0), (6, 2), (4, 3), (4, 1), (2, 2), (2, 1), (4, -2), (1, -3), (3, -1), (0, -2), (1, -1)],
    [(7, 0), (8, 0), (4, 0), (5, 0), (3, 0), (3, 4), (2, 6), (2, 2), (1, 4), (1, 2), (-1, -4), (-4, -6), (0, -2), (-3, -4), (-1, -2)],
    [(5, 0), (5, 0), (3, 0), (3, 0), (2, 0), (3, 2), (2, 3), (2, 1), (1, 2), (1, 1), (1, -2), (-1, -3), (1, -1), (-1, -2), (0, -1)]]

/-- Last 10 rows of `Ae` (as literals). -/
def restA : List (List E) :=
  [[(5, -4), (0, -6), (4, -2), (-1, -4), (1, -2), (13, 0), (12, 0), (8, 0), (7, 0), (5, 0), (9, 4), (6, 6), (6, 2), (3, 4), (3, 2)],
    [(0, -6), (-5, -9), (1, -3), (-4, -6), (-1, -3), (12, 0), (13, 0), (7, 0), (8, 0), (5, 0), (6, 6), (4, 9), (4, 3), (2, 6), (2, 3)],
    [(4, -2), (1, -3), (3, -1), (0, -2), (1, -1), (8, 0), (7, 0), (5, 0), (4, 0), (3, 0), (6, 2), (4, 3), (4, 1), (2, 2), (2, 1)],
    [(-1, -4), (-4, -6), (0, -2), (-3, -4), (-1, -2), (7, 0), (8, 0), (4, 0), (5, 0), (3, 0), (3, 4), (2, 6), (2, 2), (1, 4), (1, 2)],
    [(1, -2), (-1, -3), (1, -1), (-1, -2), (0, -1), (5, 0), (5, 0), (3, 0), (3, 0), (2, 0), (3, 2), (2, 3), (2, 1), (1, 2), (1, 1)],
    [(9, 4), (6, 6), (6, 2), (3, 4), (3, 2), (5, -4), (0, -6), (4, -2), (-1, -4), (1, -2), (13, 0), (12, 0), (8, 0), (7, 0), (5, 0)],
    [(6, 6), (4, 9), (4, 3), (2, 6), (2, 3), (0, -6), (-5, -9), (1, -3), (-4, -6), (-1, -3), (12, 0), (13, 0), (7, 0), (8, 0), (5, 0)],
    [(6, 2), (4, 3), (4, 1), (2, 2), (2, 1), (4, -2), (1, -3), (3, -1), (0, -2), (1, -1), (8, 0), (7, 0), (5, 0), (4, 0), (3, 0)],
    [(3, 4), (2, 6), (2, 2), (1, 4), (1, 2), (-1, -4), (-4, -6), (0, -2), (-3, -4), (-1, -2), (7, 0), (8, 0), (4, 0), (5, 0), (3, 0)],
    [(3, 2), (2, 3), (2, 1), (1, 2), (1, 1), (1, -2), (-1, -3), (1, -1), (-1, -2), (0, -1), (5, 0), (5, 0), (3, 0), (3, 0), (2, 0)]]

/-- First 5 rows of `Me` (as literals). -/
def preM : List (List E) :=
  [[(26, 0), (24, 0), (16, 0), (14, 0), (10, 0), (4, -5), (6, 0), (2, -4), (4, 1), (2, -1), (9, 5), (6, 0), (6, 4), (3, -1), (3, 1)],
    [(24, 0), (26, 0), (14, 0), (16, 0), (10, 0), (6, 0), (9, 5), (3, -1), (6, 4), (3, 1), (6, 0), (4, -5), (4, 1), (2, -4), (2, -1)],
    [(16, 0), (14, 0), (10, 0), (8, 0), (6, 0), (2, -4), (3, -1), (1, -3), (2, 0), (1, -1), (6, 4), (4, 1), (4, 3), (2, 0), (2, 1)],
    [(14, 0), (16, 0), (8, 0), (10, 0), (6, 0), (4, 1), (6, 4), (2, 0), (4, 3), (2, 1), (3, -1), (2, -4), (2, 0), (1, -3), (1, -1)],
    [(10, 0), (10, 0), (6, 0), (6, 0), (4, 0), (2, -1), (3, 1), (1, -1), (2, 1), (1, 0), (3, 1), (2, -1), (2, 1), (1, -1), (1, 0)]]

/-- Last 10 rows of `Me` (as literals). -/
def restM : List (List E) :=
  [[(9, 5), (6, 0), (6, 4), (3, -1), (3, 1), (26, 0), (24, 0), (16, 0), (14, 0), (10, 0), (4, -5), (6, 0), (2, -4), (4, 1), (2, -1)],
    [(6, 0), (4, -5), (4, 1), (2, -4), (2, -1), (24, 0), (26, 0), (14, 0), (16, 0), (10, 0), (6, 0), (9, 5), (3, -1), (6, 4), (3, 1)],
    [(6, 4), (4, 1), (4, 3), (2, 0), (2, 1), (16, 0), (14, 0), (10, 0), (8, 0), (6, 0), (2, -4), (3, -1), (1, -3), (2, 0), (1, -1)],
    [(3, -1), (2, -4), (2, 0), (1, -3), (1, -1), (14, 0), (16, 0), (8, 0), (10, 0), (6, 0), (4, 1), (6, 4), (2, 0), (4, 3), (2, 1)],
    [(3, 1), (2, -1), (2, 1), (1, -1), (1, 0), (10, 0), (10, 0), (6, 0), (6, 0), (4, 0), (2, -1), (3, 1), (1, -1), (2, 1), (1, 0)],
    [(4, -5), (6, 0), (2, -4), (4, 1), (2, -1), (9, 5), (6, 0), (6, 4), (3, -1), (3, 1), (26, 0), (24, 0), (16, 0), (14, 0), (10, 0)],
    [(6, 0), (9, 5), (3, -1), (6, 4), (3, 1), (6, 0), (4, -5), (4, 1), (2, -4), (2, -1), (24, 0), (26, 0), (14, 0), (16, 0), (10, 0)],
    [(2, -4), (3, -1), (1, -3), (2, 0), (1, -1), (6, 4), (4, 1), (4, 3), (2, 0), (2, 1), (16, 0), (14, 0), (10, 0), (8, 0), (6, 0)],
    [(4, 1), (6, 4), (2, 0), (4, 3), (2, 1), (3, -1), (2, -4), (2, 0), (1, -3), (1, -1), (14, 0), (16, 0), (8, 0), (10, 0), (6, 0)],
    [(2, -1), (3, 1), (1, -1), (2, 1), (1, 0), (3, 1), (2, -1), (2, 1), (1, -1), (1, 0), (10, 0), (10, 0), (6, 0), (6, 0), (4, 0)]]

theorem rowsOf_Ae : rowsOf Ae = preA ++ restA := by decide +kernel
theorem rowsOf_Me : rowsOf Me = preM ++ restM := by decide +kernel

end BosonBunching
