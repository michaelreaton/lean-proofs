import Pentagulation.PentagulationStripTables
import Pentagulation.PentagulationSixJoin

/-!
# Cap piece Cap51: cap C5 with one more strip

Generated from the cap-and-strip description of the minimum pentagulations
(caps C3, C4, C5): the dual disk is cut at a separating triangle of the strip,
which is a three-edge cut of the pentagulation. Face lists are directed darts,
starting at the socket on the first three faces. The checks are the same as
for the pieces in `PentagulationStrip*`, plus the invariant of
`PentagulationSixBasic` and the absence of degree-four vertices next to the
socket.
-/

namespace Pentagulation.Six.Cap51

open Function Strip

def data : Tables 28 86 where
  tails := #[
    27, 20, 25, 26, 23, 21, 24, 22, 19, 27, 19, 18, 27, 18, 17, 20, 6, 5, 14, 25, 15, 15, 16, 22,
    24, 6, 25, 20, 17, 16, 15, 16, 17, 18, 19, 22, 24, 21, 8, 7, 6, 21, 23, 10, 9, 8, 23, 26, 12,
    11, 10, 14, 13, 12, 26, 25, 5, 0, 4, 13, 14, 6, 7, 1, 0, 5, 8, 9, 2, 1, 7, 10, 11, 3, 2, 9,
    12, 13, 4, 3, 11, 0, 1, 2, 3, 4
  ]
  reverses := #[
    15, 26, 54, 46, 41, 36, 23, 34, 9, 8, 33, 12, 11, 32, 27, 0, 65, 60, 55, 30, 25, 29, 35, 6,
    40, 20, 1, 14, 31, 21, 19, 28, 13, 10, 7, 22, 5, 45, 70, 61, 24, 4, 50, 75, 66, 37, 3, 53,
    80, 71, 42, 59, 76, 47, 2, 18, 64, 85, 77, 51, 17, 39, 69, 81, 56, 16, 44, 74, 82, 62, 38,
    49, 79, 83, 67, 43, 52, 58, 84, 72, 48, 63, 68, 73, 78, 57
  ]
  turns := #[
    12, 27, 55, 47, 42, 37, 24, 35, 10, 0, 34, 13, 9, 33, 28, 1, 61, 56, 51, 26, 21, 30, 31, 7,
    36, 16, 2, 15, 32, 22, 20, 29, 14, 11, 8, 23, 6, 41, 66, 62, 25, 5, 46, 71, 67, 38, 4, 54,
    76, 72, 43, 60, 77, 48, 3, 19, 65, 81, 78, 52, 18, 40, 70, 82, 57, 17, 45, 75, 83, 63, 39,
    50, 80, 84, 68, 44, 53, 59, 85, 73, 49, 64, 69, 74, 79, 58
  ]
  atVertex := #[
    57, 63, 68, 73, 58, 17, 16, 39, 38, 44, 43, 49, 48, 52, 18, 20, 22, 14, 11, 8, 1, 5, 7, 4, 6,
    2, 3, 0
  ]
  atEdge := #[
    0x403900005100, 0x450000000052003f, 0x4a000000000053004400, 0x4f0000000000005400490000,
    0x3a0000000000000000004e000055, 0x110000000000000041000000000038,
    0x28000000000000000019000000000000003d00100000000000, 0x460027000000003e00,
    0x2d000000000000000000000042002600000000000000, 0x4b002c0000000000430000,
    0x32000000000000000000000047002b000000000000000000, 0x50003100000000000048000000,
    0x350000000000000000000000004c00300000000000000000000000, 0x3b0034000000000000004d00000000,
    0x12000000000000000000000033000000000000003c0000000000,
    0x1e00000000000000001500000000000000000014000000000000,
    0x16000000001f001d000000000000000000000000000000,
    0xe0020001c00000000000000000000000000000000,
    0xb0000000000000021000d0000000000000000000000000000000000,
    0x800000000220000000a000000000000000000000000000000000000,
    0xf0001000000000000001b0000000000000000000000000000000000,
    0x5290000000000000000000000000000250000000000000000,
    0x17000000000700002300000000000000000000000000000000,
    0x2e0000000004000000000000000000002a00000000000000000000,
    0x624000000000000000000000000000018000000000000,
    0x200000000001a0000000013370000000000000000000000000000,
    0x360003000000000000000000002f000000000000000000000000,
    0x90c000000000000000000000000000000000000
  ]
  neighbors := #[
    50, 133, 522, 2068, 8201, 16449, 16810144, 322, 2097792, 1284, 8391168, 5128, 67119104,
    20496, 33562656, 33620032, 4358144, 1376256, 134873088, 138674176, 167903232, 25166080,
    17367040, 69207040, 6291520, 68206592, 41947136, 1835008
  ]

theorem valid : data.Valid where
  reversing := by decide +kernel
  loopless := by decide +kernel
  inverse := by decide +kernel
  at_vertex := by decide +kernel
  turns_at_vertex := by decide +kernel
  reaches := by decide +kernel

def map := data.ribbon valid

def word (face : Fin 3 ⊕ Fin 14) : List (Fin 86) :=
  match face with
  | .inl i => (#[[0, 1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11], [12, 13, 14, 15]] : Array (List (Fin 86))).getD i.val []
  | .inr i => (#[
    [16, 17, 18, 19, 20], [21, 22, 23, 24, 25], [26, 27, 28, 29, 30], [31, 32, 33, 34, 35],
    [36, 37, 38, 39, 40], [41, 42, 43, 44, 45], [46, 47, 48, 49, 50], [51, 52, 53, 54, 55],
    [56, 57, 58, 59, 60], [61, 62, 63, 64, 65], [66, 67, 68, 69, 70], [71, 72, 73, 74, 75],
    [76, 77, 78, 79, 80], [81, 82, 83, 84, 85]
  ] : Array (List (Fin 86))).getD i.val []

def owner (a : Fin 86) : Fin 3 ⊕ Fin 14 :=
  let label := (#[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5,
    6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11,
    11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 16,
    16, 16, 16, 16
  ] : Array ℕ).getD a.val 0
  if label < 3 then .inl (Fin.ofNat 3 label) else .inr (Fin.ofNat 14 (label - 3))

def socket : Socket map :=
  data.socket valid 27 ![0, 9, 12]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def faces : SocketFaces socket (Fin 14) where
  book := data.faces valid word owner (by decide +kernel) (by decide +kernel) (by decide +kernel)
  front := by decide +kernel
  spin := by decide +kernel

theorem boundary_length : (faces.book.word (.inl 0)).length = 9 := rfl
theorem triangle_length : (faces.book.word (.inl 1)).length = 3 := rfl
theorem quad_length : (faces.book.word (.inl 2)).length = 4 := rfl

theorem pentagons (f : Fin 14) : (faces.book.word (.inr f)).length = 5 := by
  revert f
  decide +kernel

theorem mask_edges : ∀ x y : Fin 28, (data.mask x.val).testBit y.val = true →
    data.tail (data.edgeDart x y) = x ∧ data.tail (data.rev (data.edgeDart x y)) = y := by
  decide +kernel

theorem row0 : Certificate.row data.mask 28 4 0 = true := by decide +kernel
theorem row1 : Certificate.row data.mask 28 4 1 = true := by decide +kernel
theorem row2 : Certificate.row data.mask 28 4 2 = true := by decide +kernel
theorem row3 : Certificate.row data.mask 28 4 3 = true := by decide +kernel
theorem row4 : Certificate.row data.mask 28 4 4 = true := by decide +kernel
theorem row5 : Certificate.row data.mask 28 4 5 = true := by decide +kernel
theorem row6 : Certificate.row data.mask 28 4 6 = true := by decide +kernel
theorem row7 : Certificate.row data.mask 28 4 7 = true := by decide +kernel
theorem row8 : Certificate.row data.mask 28 4 8 = true := by decide +kernel
theorem row9 : Certificate.row data.mask 28 4 9 = true := by decide +kernel
theorem row10 : Certificate.row data.mask 28 4 10 = true := by decide +kernel
theorem row11 : Certificate.row data.mask 28 4 11 = true := by decide +kernel
theorem row12 : Certificate.row data.mask 28 4 12 = true := by decide +kernel
theorem row13 : Certificate.row data.mask 28 4 13 = true := by decide +kernel
theorem row14 : Certificate.row data.mask 28 4 14 = true := by decide +kernel
theorem row15 : Certificate.row data.mask 28 4 15 = true := by decide +kernel
theorem row16 : Certificate.row data.mask 28 4 16 = true := by decide +kernel
theorem row17 : Certificate.row data.mask 28 4 17 = true := by decide +kernel
theorem row18 : Certificate.row data.mask 28 4 18 = true := by decide +kernel
theorem row19 : Certificate.row data.mask 28 4 19 = true := by decide +kernel
theorem row20 : Certificate.row data.mask 28 4 20 = true := by decide +kernel
theorem row21 : Certificate.row data.mask 28 4 21 = true := by decide +kernel
theorem row22 : Certificate.row data.mask 28 4 22 = true := by decide +kernel
theorem row23 : Certificate.row data.mask 28 4 23 = true := by decide +kernel
theorem row24 : Certificate.row data.mask 28 4 24 = true := by decide +kernel
theorem row25 : Certificate.row data.mask 28 4 25 = true := by decide +kernel
theorem row26 : Certificate.row data.mask 28 4 26 = true := by decide +kernel
theorem row27 : Certificate.row data.mask 28 4 27 = true := by decide +kernel
theorem row28 : Certificate.row data.mask 28 4 28 = true := by decide +kernel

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
  · exact row27
  · exact row28
  )

/-- The cap as a piece of the strip construction. -/
def piece : Piece 9 (9 + 5) where
  V := Fin 28
  D := Fin 86
  F := Fin 14
  map := map
  socket := socket
  faces := faces
  robust := robust
  count := by simp
  euler := by decide
  boundary_min := by decide
  boundary := boundary_length
  triangle := triangle_length
  quad := quad_length
  pentagons := pentagons

theorem cinv_eq : cinv map (word (.inl 0)) = (1, 0) := by decide +kernel

theorem piece_inv : pieceInv piece = (1, 0) :=
  (rinv_eq_cinv map (word (.inl 0))).trans cinv_eq

theorem clean_table : ∀ x, (Finset.univ.filter fun e => map.tail e = x).card = 4 →
    ¬ ∃ d, map.tail d = x ∧ map.tail (map.rev d) = 27 := by
  decide +kernel

theorem piece_clean : PieceClean piece := (clean_iff map _).mpr clean_table

end Pentagulation.Six.Cap51
