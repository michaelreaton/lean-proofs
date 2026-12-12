import SixCell.SixCellData

/-!
# Possible inner products with four vertices of a regular tetrahedron

Use twice the inner products as coordinates. For four unit vectors with
mutual doubled inner products φ the Gram equation is
  (2 + 3φ) ∑ tᵢ² - φ(∑ tᵢ)² = 2(2-φ)(2+3φ).
Filter the 9⁴ tuples using this necessary equation in the golden integers.
-/

noncomputable section
namespace SixCell
namespace Coordinates

def letters : List Z := [(2,0),(-2,0),(0,1),(0,-1),(-1,1),(1,-1),(1,0),(-1,0),(0,0)]

def digitSum (q : P) : Z := plus (plus q.1 q.2.1) (plus q.2.2.1 q.2.2.2)

def defect (q : P) : Z :=
  plus (times (2,3) (dot q q))
    (plus (times (0,-1) (times (digitSum q) (digitSum q)))
      (times (-4,2) (2,3)))

def test (q : P) : Bool :=
  let a := (defect q).1
  let b := (defect q).2
  a*a + a*b == b*b

def candidates : List P :=
  letters.flatMap fun a => letters.flatMap fun b => letters.flatMap fun c =>
    (letters.map fun d => (a,b,c,d)).filter test

theorem count : candidates.length = 120 := by decide +kernel

end Coordinates
end SixCell
