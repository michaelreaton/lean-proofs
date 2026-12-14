import Pentagulation.PentagulationStripTables
import Pentagulation.PentagulationStripFaces

/-!
# LeftCap piece of the pentagulation strip

Vertex and dart labels come from cutting an enumerated class 7 seed for the
problem in arXiv:2412.09161 at the two separating triangles. Face lists
are given as directed darts, starting at the socket on the first three faces.
The adjacency masks and the inverse incidence table are checked against
those same darts.
-/

namespace Pentagulation.Strip.LeftCap

open Function

def data : Tables 22 68 where
  tails := #[
    21, 20, 19, 18, 17, 16, 21, 16, 0, 21, 0, 1, 20, 1, 3, 2, 19, 20, 2, 5, 4, 18, 19, 4, 7, 6,
    17, 18, 6, 9, 8, 16, 17, 16, 8, 10, 1, 0, 1, 10, 12, 11, 3, 3, 11, 13, 5, 2, 5, 13, 14, 7, 4,
    7, 14, 15, 9, 6, 9, 15, 12, 10, 8, 12, 15, 14, 13, 11
  ]
  reverses := #[
    12, 16, 21, 26, 31, 6, 5, 37, 9, 8, 36, 17, 0, 42, 47, 22, 1, 11, 46, 52, 27, 2, 15, 51, 57,
    32, 3, 20, 56, 62, 33, 4, 25, 30, 61, 38, 10, 7, 35, 60, 67, 43, 13, 41, 66, 48, 18, 14, 45,
    65, 53, 23, 19, 50, 64, 58, 28, 24, 55, 63, 39, 34, 29, 59, 54, 49, 44, 40
  ]
  turns := #[
    9, 17, 22, 27, 32, 7, 0, 33, 10, 6, 37, 13, 1, 38, 43, 18, 2, 12, 47, 48, 23, 3, 16, 52, 53,
    28, 4, 21, 57, 58, 34, 5, 26, 31, 62, 39, 11, 8, 36, 61, 63, 44, 14, 42, 67, 49, 19, 15, 46,
    66, 54, 24, 20, 51, 65, 59, 29, 25, 56, 64, 40, 35, 30, 60, 55, 50, 45, 41
  ]
  atVertex := #[8, 11, 15, 14, 20, 19, 25, 24, 30, 29, 35, 41, 40, 45, 50, 55, 5, 4, 3, 2, 1, 0]
  atEdge := #[
    0x8000000002500000000000000000000000000000a00, 0xb000000000000000000260000000000000d000024,
    0xf0000000000000000000000000012002f000000, 0x2b00000000000000000e2a00,
    0x14000000000000000000001700340000000000, 0x30000000000000000013002e0000,
    0x19000000000000001c003900000000000000, 0x350000000000000018003300000000,
    0x1e0000000000223e000000000000000000, 0x3a0000000000001d0038000000000000,
    0x270000003d0000000000002300, 0x2c43000000000000000029000000,
    0x3f000000283c00000000000000000000, 0x3100004200000000002d0000000000,
    0x36004100000000003200000000000000, 0x40003b000037000000000000000000,
    0x50000001f0000000000000000210000000000000007, 0x1a000400000000000000000020000000000000,
    0x1500030000000000000000000000001b00000000, 0x100002000000000000000000000000000000160000,
    0xc000100000000000000000000000000000000001100, 0x600000000000000000000000000000009
  ]
  neighbors := #[
    2162690, 1049609, 524328, 2054, 262304, 8212, 131712, 16464, 67072, 33088, 4354, 12296,
    35840, 18464, 41088, 20992, 2228481, 327744, 655376, 1310724, 2621442, 1114113
  ]

private theorem valid : data.Valid where
  reversing := by decide +kernel
  loopless := by decide +kernel
  inverse := by decide +kernel
  at_vertex := by decide +kernel
  turns_at_vertex := by decide +kernel
  reaches := by decide +kernel

def map := data.ribbon valid

private def word (face : Fin 3 ⊕ Fin 11) : List (Fin 68) :=
  match face with
  | .inl i => (#[[0, 1, 2, 3, 4, 5], [6, 7, 8], [9, 10, 11, 12]] : Array (List (Fin 68))).getD i.val []
  | .inr i => (#[
    [13, 14, 15, 16, 17], [18, 19, 20, 21, 22], [23, 24, 25, 26, 27], [28, 29, 30, 31, 32],
    [33, 34, 35, 36, 37], [38, 39, 40, 41, 42], [43, 44, 45, 46, 47], [48, 49, 50, 51, 52],
    [53, 54, 55, 56, 57], [58, 59, 60, 61, 62], [63, 64, 65, 66, 67]
  ] : Array (List (Fin 68))).getD i.val []

private def owner (a : Fin 68) : Fin 3 ⊕ Fin 11 :=
  let label := (#[
    0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6,
    6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11,
    12, 12, 12, 12, 12, 13, 13, 13, 13, 13
  ] : Array ℕ).getD a.val 0
  if label < 3 then .inl (Fin.ofNat 3 label) else .inr (Fin.ofNat 11 (label - 3))

def socket : Socket map :=
  data.socket valid 21 ![0, 6, 9]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def faces : SocketFaces socket (Fin 11) where
  book := data.faces valid word owner (by decide +kernel) (by decide +kernel) (by decide +kernel)
  front := by decide +kernel
  spin := by decide +kernel

theorem boundary_length : (faces.book.word (.inl 0)).length = 6 := rfl
theorem triangle_length : (faces.book.word (.inl 1)).length = 3 := rfl
theorem quad_length : (faces.book.word (.inl 2)).length = 4 := rfl

theorem pentagons (f : Fin 11) : (faces.book.word (.inr f)).length = 5 := by
  revert f
  decide +kernel

private theorem mask_edges : ∀ x y : Fin 22, (data.mask x.val).testBit y.val = true →
    data.tail (data.edgeDart x y) = x ∧ data.tail (data.rev (data.edgeDart x y)) = y := by
  decide +kernel

private theorem row0 : Certificate.row data.mask 22 5 0 = true := by decide +kernel
private theorem row1 : Certificate.row data.mask 22 5 1 = true := by decide +kernel
private theorem row2 : Certificate.row data.mask 22 5 2 = true := by decide +kernel
private theorem row3 : Certificate.row data.mask 22 5 3 = true := by decide +kernel
private theorem row4 : Certificate.row data.mask 22 5 4 = true := by decide +kernel
private theorem row5 : Certificate.row data.mask 22 5 5 = true := by decide +kernel
private theorem row6 : Certificate.row data.mask 22 5 6 = true := by decide +kernel
private theorem row7 : Certificate.row data.mask 22 5 7 = true := by decide +kernel
private theorem row8 : Certificate.row data.mask 22 5 8 = true := by decide +kernel
private theorem row9 : Certificate.row data.mask 22 5 9 = true := by decide +kernel
private theorem row10 : Certificate.row data.mask 22 5 10 = true := by decide +kernel
private theorem row11 : Certificate.row data.mask 22 5 11 = true := by decide +kernel
private theorem row12 : Certificate.row data.mask 22 5 12 = true := by decide +kernel
private theorem row13 : Certificate.row data.mask 22 5 13 = true := by decide +kernel
private theorem row14 : Certificate.row data.mask 22 5 14 = true := by decide +kernel
private theorem row15 : Certificate.row data.mask 22 5 15 = true := by decide +kernel
private theorem row16 : Certificate.row data.mask 22 5 16 = true := by decide +kernel
private theorem row17 : Certificate.row data.mask 22 5 17 = true := by decide +kernel
private theorem row18 : Certificate.row data.mask 22 5 18 = true := by decide +kernel
private theorem row19 : Certificate.row data.mask 22 5 19 = true := by decide +kernel
private theorem row20 : Certificate.row data.mask 22 5 20 = true := by decide +kernel
private theorem row21 : Certificate.row data.mask 22 5 21 = true := by decide +kernel
private theorem row22 : Certificate.row data.mask 22 5 22 = true := by decide +kernel

theorem robust : Robust map.graph := data.robust valid (by decide +kernel) mask_edges 5 (by
  intro a
  fin_cases a
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  )

end Pentagulation.Strip.LeftCap
