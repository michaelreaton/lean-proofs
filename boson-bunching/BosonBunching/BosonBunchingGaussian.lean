/-!
# Gaussian-integer data for the 19-photon positive-overlap witness (core Lean only)

The witness: 19 photons, spatial entries `u_x, v_x ∈ ℤ[i]` of the two
observed output rows (before normalisation by `√274`; a 20th, vacuum, input column
`(1 + 2i, 1 + 2i)` makes the rows orthonormal), and internal state index `s_x ∈ {-1, 0, 1}`
with internal vectors `(4, 3s)/5` for `s = ±1` and `(1, 0)` for `s = 0`. Photons are listed
with identical photons adjacent (the order of input modes in the theorem).

* `Ae19 x y = conj u_x u_y + conj v_x v_y` — `274 · H`;
* `Fe19 x y = 25 ⟨φ_x|φ_y⟩` (real integers `25, 20, 7`);
* `Me19 = Ae19 · Fe19` — `6850 · (H ⊙ S)`.

`preLin` runs the Glynn recursion breadth-first on a weighted list of column-sum vectors,
merging equal vectors (identical photons give equal vectors); the remaining rows are
evaluated by `glyG` from each merged vector.
-/

namespace BosonBunching

/-- `ℤ[i]` as pairs `(a, b) ↦ a + b i`. -/
abbrev G := Int × Int

def gAdd : G → G → G | (a, b), (c, d) => (a + c, b + d)
def gSub : G → G → G | (a, b), (c, d) => (a - c, b - d)
def gMul : G → G → G | (a, b), (c, d) => (a * c - b * d, a * d + b * c)
def gConj : G → G | (a, b) => (a, -b)
def gSmul (w : Int) : G → G | (a, b) => (w * a, w * b)

def gProd : List G → G
  | [] => (1, 0)
  | x :: xs => gMul x (gProd xs)

/-- Glynn sign recursion over `ℤ[i]`. -/
def glyG : List (List G) → List G → G
  | [], c => gProd c
  | r :: rs, c => gSub (glyG rs (List.zipWith gAdd c r)) (glyG rs (List.zipWith gSub c r))

/-- Add `w · [c]` to a weighted list, merging with an equal vector if present. -/
def mergeIn (w : Int) (c : List G) : List (Int × List G) → List (Int × List G)
  | [] => [(w, c)]
  | (w', c') :: L => if c' = c then (w' + w, c') :: L else (w', c') :: mergeIn w c L

/-- One Glynn row, breadth-first: `w · [c] ↦ w · [c + r] - w · [c - r]`, merged. -/
def branch (r : List G) (L : List (Int × List G)) : List (Int × List G) :=
  L.foldr (fun p acc =>
    mergeIn p.1 (List.zipWith gAdd p.2 r) (mergeIn (-p.1) (List.zipWith gSub p.2 r) acc)) []

def preLin (pre : List (List G)) (L : List (Int × List G)) : List (Int × List G) :=
  pre.foldl (fun L r => branch r L) L

/-- `∑ w · f c` over a weighted list. -/
def linSumG (f : List G → G) (L : List (Int × List G)) : G :=
  L.foldr (fun p acc => gAdd (gSmul p.1 (f p.2)) acc) (0, 0)

/-- Leaf values read from a table. -/
def tableLeafG (T : List (List G × G)) (c : List G) : G :=
  match T.find? (fun p => decide (p.1 = c)) with
  | some p => p.2
  | none => (0, 0)

/-- Photon data in input order: `(Re u, Im u, Re v, Im v, s)`. -/
def photons19 : List (Int × Int × Int × Int × Int) :=
  [(1, 0, 5, 0, 1), (1, 0, 5, 0, 1), (1, 0, 5, 0, 1), (1, 0, 5, 0, 1), (5, 0, 1, 0, -1), (5, 0, 1, 0, -1), (5, 0, 1, 0, -1), (5, 0, 1, 0, -1), (1, 0, -1, 0, 0), (1, 0, -1, 0, 0), (1, 0, -1, 0, 0), (1, -2, 5, 0, 1), (1, 2, 5, 0, 1), (4, -1, -4, -1, 0), (4, 1, -4, 1, 0), (5, -3, -5, -3, 0), (5, 0, 1, -2, -1), (5, 0, 1, 2, -1), (5, 3, -5, 3, 0)]

def rest19A : List (List G) :=
  [[(26, 2), (26, 2), (26, 2), (26, 2), (10, 10), (10, 10), (10, 10), (10, 10), (-4, 2), (-4, 2), (-4, 2), (30, 0), (22, 4), (-14, 2), (-18, 14), (-14, -8), (10, 0), (10, 20), (-26, 28)],
   [(26, -2), (26, -2), (26, -2), (26, -2), (10, -10), (10, -10), (10, -10), (10, -10), (-4, -2), (-4, -2), (-4, -2), (22, -4), (30, 0), (-18, -14), (-14, -2), (-26, -28), (10, -20), (10, 0), (-14, 8)],
   [(-16, 6), (-16, 6), (-16, 6), (-16, 6), (16, 6), (16, 6), (16, 6), (16, 6), (8, 0), (8, 0), (8, 0), (-14, -2), (-18, 14), (34, 0), (30, 0), (46, 0), (18, 14), (14, -2), (34, 0)],
   [(-16, -6), (-16, -6), (-16, -6), (-16, -6), (16, -6), (16, -6), (16, -6), (16, -6), (8, 0), (8, 0), (8, 0), (-18, -14), (-14, 2), (30, 0), (34, 0), (34, 0), (14, 2), (18, -14), (46, 0)],
   [(-20, 18), (-20, 18), (-20, 18), (-20, 18), (20, 18), (20, 18), (20, 18), (20, 18), (10, 0), (10, 0), (10, 0), (-14, 8), (-26, 28), (46, 0), (34, 0), (68, 0), (26, 28), (14, 8), (32, 0)],
   [(10, 10), (10, 10), (10, 10), (10, 10), (26, 2), (26, 2), (26, 2), (26, 2), (4, -2), (4, -2), (4, -2), (10, 0), (10, 20), (18, -14), (14, -2), (26, -28), (30, 0), (22, 4), (14, 8)],
   [(10, -10), (10, -10), (10, -10), (10, -10), (26, -2), (26, -2), (26, -2), (26, -2), (4, 2), (4, 2), (4, 2), (10, -20), (10, 0), (14, 2), (18, 14), (14, -8), (22, -4), (30, 0), (26, 28)],
   [(-20, -18), (-20, -18), (-20, -18), (-20, -18), (20, -18), (20, -18), (20, -18), (20, -18), (10, 0), (10, 0), (10, 0), (-26, -28), (-14, -8), (34, 0), (46, 0), (32, 0), (14, -8), (26, -28), (68, 0)]]


def rest19M : List (List G) :=
  [[(650, 50), (650, 50), (650, 50), (650, 50), (70, 70), (70, 70), (70, 70), (70, 70), (-80, 40), (-80, 40), (-80, 40), (750, 0), (550, 100), (-280, 40), (-360, 280), (-280, -160), (70, 0), (70, 140), (-520, 560)],
   [(650, -50), (650, -50), (650, -50), (650, -50), (70, -70), (70, -70), (70, -70), (70, -70), (-80, -40), (-80, -40), (-80, -40), (550, -100), (750, 0), (-360, -280), (-280, -40), (-520, -560), (70, -140), (70, 0), (-280, 160)],
   [(-320, 120), (-320, 120), (-320, 120), (-320, 120), (320, 120), (320, 120), (320, 120), (320, 120), (200, 0), (200, 0), (200, 0), (-280, -40), (-360, 280), (850, 0), (750, 0), (1150, 0), (360, 280), (280, -40), (850, 0)],
   [(-320, -120), (-320, -120), (-320, -120), (-320, -120), (320, -120), (320, -120), (320, -120), (320, -120), (200, 0), (200, 0), (200, 0), (-360, -280), (-280, 40), (750, 0), (850, 0), (850, 0), (280, 40), (360, -280), (1150, 0)],
   [(-400, 360), (-400, 360), (-400, 360), (-400, 360), (400, 360), (400, 360), (400, 360), (400, 360), (250, 0), (250, 0), (250, 0), (-280, 160), (-520, 560), (1150, 0), (850, 0), (1700, 0), (520, 560), (280, 160), (800, 0)],
   [(70, 70), (70, 70), (70, 70), (70, 70), (650, 50), (650, 50), (650, 50), (650, 50), (80, -40), (80, -40), (80, -40), (70, 0), (70, 140), (360, -280), (280, -40), (520, -560), (750, 0), (550, 100), (280, 160)],
   [(70, -70), (70, -70), (70, -70), (70, -70), (650, -50), (650, -50), (650, -50), (650, -50), (80, 40), (80, 40), (80, 40), (70, -140), (70, 0), (280, 40), (360, 280), (280, -160), (550, -100), (750, 0), (520, 560)],
   [(-400, -360), (-400, -360), (-400, -360), (-400, -360), (400, -360), (400, -360), (400, -360), (400, -360), (250, 0), (250, 0), (250, 0), (-520, -560), (-280, -160), (850, 0), (1150, 0), (800, 0), (280, -160), (520, -560), (1700, 0)]]


def ph19 (x : Nat) : Int × Int × Int × Int × Int := photons19.getD x (0, 0, 0, 0, 0)
/-- Spatial entries of photon `x` in the two observed rows. -/
def u19 (x : Nat) : G := ((ph19 x).1, (ph19 x).2.1)
def v19 (x : Nat) : G := ((ph19 x).2.2.1, (ph19 x).2.2.2.1)
/-- Internal state index `s_x ∈ {-1, 0, 1}`. -/
def s19 (x : Nat) : Int := (ph19 x).2.2.2.2
/-- `5 φ` for state index `s`. -/
def st19 (s : Int) : Int × Int := if s = 0 then (5, 0) else (4, 3 * s)

def Ae19 (x y : Nat) : G := gAdd (gMul (gConj (u19 x)) (u19 y)) (gMul (gConj (v19 x)) (v19 y))
def Fe19 (x y : Nat) : G :=
  ((st19 (s19 x)).1 * (st19 (s19 y)).1 + (st19 (s19 x)).2 * (st19 (s19 y)).2, 0)
def Me19 (x y : Nat) : G := gMul (Ae19 x y) (Fe19 x y)

def rowsOf19 (f : Nat → Nat → G) : List (List G) :=
  List.ofFn fun (i : Fin 19) => List.ofFn fun (j : Fin 19) => f i j

def zero19 : List G := List.replicate 19 (0, 0)

theorem rowsOf19_Ae_drop : (rowsOf19 Ae19).drop 11 = rest19A := by decide +kernel
theorem rowsOf19_Me_drop : (rowsOf19 Me19).drop 11 = rest19M := by decide +kernel

end BosonBunching
