import Pentagulation.PentagulationStripTables
import Pentagulation.PentagulationStripFaces

/-!
# EvenCap piece of the pentagulation strip

Vertex and dart labels come from cutting an enumerated class 7 seed for the
problem in arXiv:2412.09161 at the two separating triangles. Face lists
are given as directed darts, starting at the socket on the first three faces.
The adjacency masks and the inverse incidence table are checked against
those same darts.
-/

namespace Pentagulation.Strip.EvenCap

open Function

def data : Tables 26 80 where
  tails := #[
    25, 24, 23, 22, 21, 20, 19, 18, 25, 18, 0, 25, 0, 1, 24, 1, 3, 2, 23, 24, 2, 5, 4, 22, 23, 4,
    7, 6, 21, 22, 6, 9, 8, 20, 21, 8, 11, 10, 19, 20, 10, 12, 0, 18, 19, 0, 12, 13, 3, 1, 3, 13,
    14, 5, 2, 5, 14, 15, 7, 4, 7, 15, 16, 9, 6, 9, 16, 17, 11, 8, 11, 17, 13, 12, 10, 13, 17, 16,
    15, 14
  ]
  reverses := #[
    14, 18, 23, 28, 33, 38, 43, 8, 7, 42, 11, 10, 49, 19, 0, 48, 54, 24, 1, 13, 53, 59, 29, 2,
    17, 58, 64, 34, 3, 22, 63, 69, 39, 4, 27, 68, 74, 44, 5, 32, 73, 45, 9, 6, 37, 41, 72, 50,
    15, 12, 47, 79, 55, 20, 16, 52, 78, 60, 25, 21, 57, 77, 65, 30, 26, 62, 76, 70, 35, 31, 67,
    75, 46, 40, 36, 71, 66, 61, 56, 51
  ]
  turns := #[
    11, 19, 24, 29, 34, 39, 44, 9, 0, 43, 12, 8, 45, 15, 1, 49, 50, 20, 2, 14, 54, 55, 25, 3, 18,
    59, 60, 30, 4, 23, 64, 65, 35, 5, 28, 69, 70, 40, 6, 33, 74, 46, 10, 7, 38, 42, 73, 51, 16,
    13, 48, 75, 56, 21, 17, 53, 79, 61, 26, 22, 58, 78, 66, 31, 27, 63, 77, 71, 36, 32, 68, 76,
    47, 41, 37, 72, 67, 62, 57, 52
  ]
  atVertex := #[
    10, 13, 17, 16, 22, 21, 27, 26, 32, 31, 37, 36, 41, 47, 52, 57, 62, 67, 7, 6, 5, 4, 3, 2, 1,
    0
  ]
  atEdge := #[
    0xa0000000000002a00000000002d000000000000000000000c00,
    0xd00000000000000000000000000000000000000000f000031,
    0x110000000000000000000000000000000000140036000000, 0x3200000000000000000000103000,
    0x16000000000000000000000000000019003b0000000000, 0x370000000000000000001500350000,
    0x1b00000000000000000000001e004000000000000000, 0x3c00000000000000001a003a00000000,
    0x200000000000000000230045000000000000000000, 0x41000000000000001f003f000000000000,
    0x25000000000000284a0000000000000000000000, 0x460000000000002400440000000000000000,
    0x2e00004900000000000000000029, 0x4b000033004800000000000000002f000000,
    0x38004f00000000000000340000000000, 0x3d004e0000000000003900000000000000,
    0x42004d00000000003e000000000000000000, 0x4c00004700430000000000000000000000,
    0x700000000002b00000000000000000000000000000000000009,
    0x260006000000000000002c00000000000000000000, 0x21000500000000000000000000270000000000000000,
    0x1c00040000000000000000000000000022000000000000,
    0x170003000000000000000000000000000000001d00000000,
    0x12000200000000000000000000000000000000000000180000,
    0xe00010000000000000000000000000000000000000000001300,
    0x800000000000000000000000000000000000b
  ]
  neighbors := #[
    33820674, 16777225, 8388648, 8198, 4194464, 16404, 2097792, 32848, 1051136, 65856, 530432,
    132352, 9217, 151560, 40992, 82048, 164352, 75776, 34078721, 1311744, 2621696, 5242944,
    10485776, 20971524, 41943042, 17039361
  ]

private theorem valid : data.Valid where
  reversing := by decide +kernel
  loopless := by decide +kernel
  inverse := by decide +kernel
  at_vertex := by decide +kernel
  turns_at_vertex := by decide +kernel
  reaches := by decide +kernel

def map := data.ribbon valid

private def word (face : Fin 3 ⊕ Fin 13) : List (Fin 80) :=
  match face with
  | .inl i => (#[[0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10], [11, 12, 13, 14]] : Array (List (Fin 80))).getD i.val []
  | .inr i => (#[
    [15, 16, 17, 18, 19], [20, 21, 22, 23, 24], [25, 26, 27, 28, 29], [30, 31, 32, 33, 34],
    [35, 36, 37, 38, 39], [40, 41, 42, 43, 44], [45, 46, 47, 48, 49], [50, 51, 52, 53, 54],
    [55, 56, 57, 58, 59], [60, 61, 62, 63, 64], [65, 66, 67, 68, 69], [70, 71, 72, 73, 74],
    [75, 76, 77, 78, 79]
  ] : Array (List (Fin 80))).getD i.val []

private def owner (a : Fin 80) : Fin 3 ⊕ Fin 13 :=
  let label := (#[
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6,
    6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11,
    11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15
  ] : Array ℕ).getD a.val 0
  if label < 3 then .inl (Fin.ofNat 3 label) else .inr (Fin.ofNat 13 (label - 3))

def socket : Socket map :=
  data.socket valid 25 ![0, 8, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def faces : SocketFaces socket (Fin 13) where
  book := data.faces valid word owner (by decide +kernel) (by decide +kernel) (by decide +kernel)
  front := by decide +kernel
  spin := by decide +kernel

theorem boundary_length : (faces.book.word (.inl 0)).length = 8 := rfl
theorem triangle_length : (faces.book.word (.inl 1)).length = 3 := rfl
theorem quad_length : (faces.book.word (.inl 2)).length = 4 := rfl

theorem pentagons (f : Fin 13) : (faces.book.word (.inr f)).length = 5 := by
  revert f
  decide +kernel

private theorem mask_edges : ∀ x y : Fin 26, (data.mask x.val).testBit y.val = true →
    data.tail (data.edgeDart x y) = x ∧ data.tail (data.rev (data.edgeDart x y)) = y := by
  decide +kernel

private theorem row0 : Certificate.row data.mask 26 4 0 = true := by decide +kernel
private theorem row1 : Certificate.row data.mask 26 4 1 = true := by decide +kernel
private theorem row2 : Certificate.row data.mask 26 4 2 = true := by decide +kernel
private theorem row3 : Certificate.row data.mask 26 4 3 = true := by decide +kernel
private theorem row4 : Certificate.row data.mask 26 4 4 = true := by decide +kernel
private theorem row5 : Certificate.row data.mask 26 4 5 = true := by decide +kernel
private theorem row6 : Certificate.row data.mask 26 4 6 = true := by decide +kernel
private theorem row7 : Certificate.row data.mask 26 4 7 = true := by decide +kernel
private theorem row8 : Certificate.row data.mask 26 4 8 = true := by decide +kernel
private theorem row9 : Certificate.row data.mask 26 4 9 = true := by decide +kernel
private theorem row10 : Certificate.row data.mask 26 4 10 = true := by decide +kernel
private theorem row11 : Certificate.row data.mask 26 4 11 = true := by decide +kernel
private theorem row12 : Certificate.row data.mask 26 4 12 = true := by decide +kernel
private theorem row13 : Certificate.row data.mask 26 4 13 = true := by decide +kernel
private theorem row14 : Certificate.row data.mask 26 4 14 = true := by decide +kernel
private theorem row15 : Certificate.row data.mask 26 4 15 = true := by decide +kernel
private theorem row16 : Certificate.row data.mask 26 4 16 = true := by decide +kernel
private theorem row17 : Certificate.row data.mask 26 4 17 = true := by decide +kernel
private theorem row18 : Certificate.row data.mask 26 4 18 = true := by decide +kernel
private theorem row19 : Certificate.row data.mask 26 4 19 = true := by decide +kernel
private theorem row20 : Certificate.row data.mask 26 4 20 = true := by decide +kernel
private theorem row21 : Certificate.row data.mask 26 4 21 = true := by decide +kernel
private theorem row22 : Certificate.row data.mask 26 4 22 = true := by decide +kernel
private theorem row23 : Certificate.row data.mask 26 4 23 = true := by decide +kernel
private theorem row24 : Certificate.row data.mask 26 4 24 = true := by decide +kernel
private theorem row25 : Certificate.row data.mask 26 4 25 = true := by decide +kernel
private theorem row26 : Certificate.row data.mask 26 4 26 = true := by decide +kernel

theorem robust : Robust map.graph := data.robust valid (by decide +kernel) mask_edges 4 (by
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
  · exact row25
  · exact row26
  )

end Pentagulation.Strip.EvenCap
