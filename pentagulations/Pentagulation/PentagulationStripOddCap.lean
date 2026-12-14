import Pentagulation.PentagulationStripTables
import Pentagulation.PentagulationStripFaces

/-!
# OddCap piece of the pentagulation strip

Vertex and dart labels come from cutting an enumerated class 7 seed for the
problem in arXiv:2412.09161 at the two separating triangles. Face lists
are given as directed darts, starting at the socket on the first three faces.
The adjacency masks and the inverse incidence table are checked against
those same darts.
-/

namespace Pentagulation.Strip.OddCap

open Function

def data : Tables 24 74 where
  tails := #[
    23, 22, 21, 20, 19, 18, 17, 23, 17, 0, 23, 0, 1, 22, 1, 3, 2, 21, 22, 2, 6, 5, 20, 21, 5, 8,
    7, 19, 20, 7, 10, 9, 18, 19, 9, 11, 4, 17, 18, 0, 17, 4, 3, 1, 3, 12, 14, 6, 2, 11, 13, 12,
    3, 4, 6, 14, 15, 8, 5, 8, 15, 16, 10, 7, 10, 16, 13, 11, 9, 12, 13, 16, 15, 14
  ]
  reverses := #[
    13, 17, 22, 27, 32, 37, 7, 6, 39, 10, 9, 43, 18, 0, 42, 48, 23, 1, 12, 47, 58, 28, 2, 16, 57,
    63, 33, 3, 21, 62, 68, 38, 4, 26, 67, 53, 40, 5, 31, 8, 36, 52, 14, 11, 51, 73, 54, 19, 15,
    66, 69, 44, 41, 35, 46, 72, 59, 24, 20, 56, 71, 64, 29, 25, 61, 70, 49, 34, 30, 50, 65, 60,
    55, 45
  ]
  turns := #[
    10, 18, 23, 28, 33, 38, 8, 0, 40, 11, 7, 39, 14, 1, 43, 44, 19, 2, 13, 48, 54, 24, 3, 17, 58,
    59, 29, 4, 22, 63, 64, 34, 5, 27, 68, 49, 41, 6, 32, 9, 37, 53, 15, 12, 52, 69, 55, 20, 16,
    67, 70, 45, 42, 36, 47, 73, 60, 25, 21, 57, 72, 65, 30, 26, 62, 71, 50, 35, 31, 51, 66, 61,
    56, 46
  ]
  atVertex := #[
    9, 12, 16, 15, 36, 21, 20, 26, 25, 31, 30, 35, 45, 50, 46, 56, 61, 6, 5, 4, 3, 2, 1, 0
  ]
  atEdge := #[
    0x90000000000270000000000000000000000000000000b00,
    0xc0000000000000000000000000000000000000e00002b,
    0x10000000000000000000000000000013000030000000, 0x2c0000000000000034000f2a00,
    0x240000000000350000000000000029000000, 0x15000000000000000000000018003a000000000000,
    0x3600000000000000001400002f0000, 0x1a00000000000000001d003f0000000000000000,
    0x3b000000000000001900390000000000, 0x1f000000000000224400000000000000000000,
    0x400000000000001e003e00000000000000, 0x3100000043000000002300000000,
    0x2d4500000000000000000033000000, 0x4600000032420000000000000000000000,
    0x3700004900000000002e000000000000, 0x3c00480000000000380000000000000000,
    0x47004100003d00000000000000000000, 0x60000000025000000000000000000000000002800000008,
    0x2000050000000000000026000000000000000000, 0x1b0004000000000000000000002100000000000000,
    0x160003000000000000000000000000001c0000000000,
    0x1100020000000000000000000000000000000000170000,
    0xd0001000000000000000000000000000000000000001200, 0x7000000000000000000000000000000000a
  ]
  neighbors := #[
    8519682, 4194313, 2097224, 4118, 133128, 1048896, 16420, 525568, 32928, 265216, 66176, 8720,
    24584, 71680, 36928, 82176, 41984, 8650769, 655872, 1310848, 2621472, 5242884, 10485762,
    4325377
  ]

private theorem valid : data.Valid where
  reversing := by decide +kernel
  loopless := by decide +kernel
  inverse := by decide +kernel
  at_vertex := by decide +kernel
  turns_at_vertex := by decide +kernel
  reaches := by decide +kernel

def map := data.ribbon valid

private def word (face : Fin 3 ⊕ Fin 12) : List (Fin 74) :=
  match face with
  | .inl i => (#[[0, 1, 2, 3, 4, 5, 6], [7, 8, 9], [10, 11, 12, 13]] : Array (List (Fin 74))).getD i.val []
  | .inr i => (#[
    [14, 15, 16, 17, 18], [19, 20, 21, 22, 23], [24, 25, 26, 27, 28], [29, 30, 31, 32, 33],
    [34, 35, 36, 37, 38], [39, 40, 41, 42, 43], [44, 45, 46, 47, 48], [49, 50, 51, 52, 53],
    [54, 55, 56, 57, 58], [59, 60, 61, 62, 63], [64, 65, 66, 67, 68], [69, 70, 71, 72, 73]
  ] : Array (List (Fin 74))).getD i.val []

private def owner (a : Fin 74) : Fin 3 ⊕ Fin 12 :=
  let label := (#[
    0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6,
    6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11,
    12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14
  ] : Array ℕ).getD a.val 0
  if label < 3 then .inl (Fin.ofNat 3 label) else .inr (Fin.ofNat 12 (label - 3))

def socket : Socket map :=
  data.socket valid 23 ![0, 7, 10]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def faces : SocketFaces socket (Fin 12) where
  book := data.faces valid word owner (by decide +kernel) (by decide +kernel) (by decide +kernel)
  front := by decide +kernel
  spin := by decide +kernel

theorem boundary_length : (faces.book.word (.inl 0)).length = 7 := rfl
theorem triangle_length : (faces.book.word (.inl 1)).length = 3 := rfl
theorem quad_length : (faces.book.word (.inl 2)).length = 4 := rfl

theorem pentagons (f : Fin 12) : (faces.book.word (.inr f)).length = 5 := by
  revert f
  decide +kernel

private theorem mask_edges : ∀ x y : Fin 24, (data.mask x.val).testBit y.val = true →
    data.tail (data.edgeDart x y) = x ∧ data.tail (data.rev (data.edgeDart x y)) = y := by
  decide +kernel

private theorem row0 : Certificate.row data.mask 24 5 0 = true := by decide +kernel
private theorem row1 : Certificate.row data.mask 24 5 1 = true := by decide +kernel
private theorem row2 : Certificate.row data.mask 24 5 2 = true := by decide +kernel
private theorem row3 : Certificate.row data.mask 24 5 3 = true := by decide +kernel
private theorem row4 : Certificate.row data.mask 24 5 4 = true := by decide +kernel
private theorem row5 : Certificate.row data.mask 24 5 5 = true := by decide +kernel
private theorem row6 : Certificate.row data.mask 24 5 6 = true := by decide +kernel
private theorem row7 : Certificate.row data.mask 24 5 7 = true := by decide +kernel
private theorem row8 : Certificate.row data.mask 24 5 8 = true := by decide +kernel
private theorem row9 : Certificate.row data.mask 24 5 9 = true := by decide +kernel
private theorem row10 : Certificate.row data.mask 24 5 10 = true := by decide +kernel
private theorem row11 : Certificate.row data.mask 24 5 11 = true := by decide +kernel
private theorem row12 : Certificate.row data.mask 24 5 12 = true := by decide +kernel
private theorem row13 : Certificate.row data.mask 24 5 13 = true := by decide +kernel
private theorem row14 : Certificate.row data.mask 24 5 14 = true := by decide +kernel
private theorem row15 : Certificate.row data.mask 24 5 15 = true := by decide +kernel
private theorem row16 : Certificate.row data.mask 24 5 16 = true := by decide +kernel
private theorem row17 : Certificate.row data.mask 24 5 17 = true := by decide +kernel
private theorem row18 : Certificate.row data.mask 24 5 18 = true := by decide +kernel
private theorem row19 : Certificate.row data.mask 24 5 19 = true := by decide +kernel
private theorem row20 : Certificate.row data.mask 24 5 20 = true := by decide +kernel
private theorem row21 : Certificate.row data.mask 24 5 21 = true := by decide +kernel
private theorem row22 : Certificate.row data.mask 24 5 22 = true := by decide +kernel
private theorem row23 : Certificate.row data.mask 24 5 23 = true := by decide +kernel
private theorem row24 : Certificate.row data.mask 24 5 24 = true := by decide +kernel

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
  · exact row23
  · exact row24
  )

end Pentagulation.Strip.OddCap
