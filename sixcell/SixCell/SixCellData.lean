import SixCell.SixCellStatement

/-!
# Coordinates and distance distribution

The standard unit-radius coordinates of the regular 600-cell consist of
the eight axis points, the sixteen half-integer points, and all even
permutations of (0, ±1, ±φ, ±(φ−1))/2 with independent signs.
We store twice the coordinates as pairs of integers representing a+bφ.
-/
noncomputable section
namespace SixCell

def gold : ℝ := (1 + Real.sqrt 5) / 2

lemma golden : gold^2 = gold + 1 := by
  unfold gold
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

lemma gold_bounds : 1 < gold ∧ gold < 2 := by
  unfold gold
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]

namespace Coordinates
abbrev Z := ℤ × ℤ
abbrev P := Z × Z × Z × Z

def val (x : Z) : ℝ := x.1 + x.2 * gold

def plus (x y : Z) : Z := (x.1+y.1,x.2+y.2)
def times (x y : Z) : Z :=
  (x.1*y.1+x.2*y.2, x.1*y.2+x.2*y.1+x.2*y.2)

def dot (x y : P) : Z :=
  plus (plus (times x.1 y.1) (times x.2.1 y.2.1))
    (plus (times x.2.2.1 y.2.2.1) (times x.2.2.2 y.2.2.2))

def point (p : P) : V :=
  !₂[val p.1 / 2, val p.2.1 / 2, val p.2.2.1 / 2, val p.2.2.2 / 2]

def axes : List P := [-2,2].flatMap fun a : ℤ =>
  [((a,0),0,0,0), (0,(a,0),0,0), (0,0,(a,0),0), (0,0,0,(a,0))]

def cube : List P :=
  [-1,1].flatMap fun a : ℤ => [-1,1].flatMap fun b : ℤ =>
  [-1,1].flatMap fun c : ℤ => [-1,1].map fun d : ℤ =>
  ((a,0),(b,0),(c,0),(d,0))

def even (a b c d : Z) : List P :=
  [(a,b,c,d), (a,c,d,b), (a,d,b,c),
   (b,a,d,c), (b,d,c,a), (b,c,a,d),
   (c,a,b,d), (c,b,d,a), (c,d,a,b),
   (d,a,c,b), (d,c,b,a), (d,b,a,c)]

def shell : List P :=
  [-1,1].flatMap fun a : ℤ => [-1,1].flatMap fun b : ℤ =>
  [-1,1].flatMap fun c : ℤ => even 0 (a,0) (0,b) (-c,c)

def pts := axes ++ cube ++ shell

def hist : List Z :=
  [(4,0),(-4,0)] ++ List.replicate 30 (0,0) ++
  List.replicate 20 (2,0) ++ List.replicate 20 (-2,0) ++
  List.replicate 12 (0,2) ++ List.replicate 12 (0,-2) ++
  List.replicate 12 (-2,2) ++ List.replicate 12 (2,-2)


lemma dot_real (x y : P) : 2 * inner ℝ (point x) (point y) = val (dot x y) / 2 := by
  have h (a b : Z) : val (plus a b) = val a + val b := by
    simp [val, plus]; ring
  have k (a b : Z) : val (times a b) = val a * val b := by
    simp [val, times]
    linear_combination - (a.2 : ℝ) * b.2 * golden
  simp [dot, h, k, point, PiLp.inner_apply, Fin.sum_univ_four]
  ring

lemma valid : ∀ p ∈ pts, dot p p = (4,0) := by decide +kernel
lemma unique : pts.Nodup := by decide +kernel

def coords : List Z := [(0,0),(1,0),(-1,0),(2,0),(-2,0),(0,1),(0,-1),(-1,1),(1,-1)]

lemma coord_valid : ∀ p ∈ pts, p.1 ∈ coords ∧ p.2.1 ∈ coords ∧
    p.2.2.1 ∈ coords ∧ p.2.2.2 ∈ coords := by decide +kernel

theorem distances : ∀ p ∈ pts, (pts.map (dot p)).Perm hist := by decide +kernel

end Coordinates
end SixCell
