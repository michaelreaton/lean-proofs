import Pentagulation.PentagulationStripTables
import Pentagulation.PentagulationSixJoin

/-!
# Cap piece Cap41: cap C4 with one more strip

Generated from the cap-and-strip description of the minimum pentagulations
(caps C3, C4, C5): the dual disk is cut at a separating triangle of the strip,
which is a three-edge cut of the pentagulation. Face lists are directed darts,
starting at the socket on the first three faces. The checks are the same as
for the pieces in `PentagulationStrip*`, plus the invariant of
`PentagulationSixBasic` and the absence of degree-four vertices next to the
socket.
-/

namespace Pentagulation.Six.Cap41

open Function Strip

def data : Tables 30 92 where
  tails := #[
    29, 20, 23, 22, 25, 28, 27, 24, 21, 26, 29, 26, 19, 29, 19, 18, 20, 15, 24, 27, 14, 5, 5, 6,
    23, 16, 15, 15, 16, 17, 21, 24, 23, 20, 18, 17, 16, 17, 18, 19, 26, 21, 6, 7, 8, 22, 23, 8,
    9, 10, 25, 22, 10, 11, 12, 28, 25, 27, 28, 12, 13, 14, 14, 13, 4, 0, 5, 5, 0, 1, 7, 6, 7, 1,
    2, 9, 8, 9, 2, 3, 11, 10, 11, 3, 4, 13, 12, 4, 3, 2, 1, 0
  ]
  reverses := #[
    16, 32, 45, 50, 55, 57, 18, 30, 40, 10, 9, 39, 13, 12, 38, 33, 0, 31, 6, 61, 66, 26, 71, 46,
    36, 27, 21, 25, 35, 41, 7, 17, 1, 15, 37, 28, 24, 34, 14, 11, 8, 29, 70, 76, 51, 2, 23, 75,
    81, 56, 3, 44, 80, 86, 58, 4, 49, 5, 54, 85, 62, 19, 60, 84, 91, 67, 20, 65, 90, 72, 42, 22,
    69, 89, 77, 47, 43, 74, 88, 82, 52, 48, 79, 87, 63, 59, 53, 83, 78, 73, 68, 64
  ]
  turns := #[
    13, 33, 46, 51, 56, 58, 19, 31, 41, 11, 0, 40, 14, 10, 39, 34, 1, 27, 7, 57, 62, 22, 67, 42,
    32, 28, 17, 26, 36, 37, 8, 18, 2, 16, 38, 29, 25, 35, 15, 12, 9, 30, 71, 72, 47, 3, 24, 76,
    77, 52, 4, 45, 81, 82, 59, 5, 50, 6, 55, 86, 63, 20, 61, 85, 87, 68, 21, 66, 91, 73, 43, 23,
    70, 90, 78, 48, 44, 75, 89, 83, 53, 49, 80, 88, 64, 60, 54, 84, 79, 74, 69, 65
  ]
  atVertex := #[
    65, 69, 74, 79, 64, 21, 23, 43, 44, 48, 49, 53, 54, 60, 20, 17, 25, 29, 15, 12, 1, 8, 3, 2,
    7, 4, 9, 6, 5, 0
  ]
  atEdge := #[
    0x415b00004400, 0x450000000049005a, 0x4a00000000004e005900, 0x4f0000000000005300580000,
    0x5400000000000000000057000040, 0x15420000000000000016000000000043,
    0x170000000000000000000000000000002a00470000000000, 0x2b0046000000004800,
    0x2c0000000000000000000000002f004c00000000000000, 0x30004b00000000004d0000,
    0x3100000000000000000000000000340051000000000000000000, 0x35005000000000000052000000,
    0x3600000000000000000000000000003b00560000000000000000000000,
    0x3c0055000000000000003f00000000, 0x3d000000000000000000000000003e00000000000000140000000000,
    0x11000000000000001b000000000000000000001a0000000000,
    0x2400000000001c0019000000000000000000000000000000,
    0x1d000025002300000000000000000000000000000000, 0xf2600220000000000000000000000000000000000,
    0xc000027000000000000000e000000000000000000000000000000000000,
    0x100000000000010000000021000000000000000000000000000000000000,
    0x8001e000000000000290000000000000000000000000000000000,
    0x3002d0000000000000000000000000000330000000000000000,
    0x20020000000180000000000000000002e000000000000,
    0x1200000000000700000000001f000000000000000000000000000000,
    0x400000000003200000000000000000000003800000000000000000000,
    0x90000000000000028000b00000000000000000000000000000000000000,
    0x3900000006000000000000000000130000000000000000000000000000,
    0x500370000000000000000000000003a000000000000000000000000,
    0xa0000000000000d00000000000000000000000000000000000000
  ]
  neighbors := #[
    50, 133, 522, 2068, 8201, 49217, 8388768, 322, 4194944, 1284, 33556992, 5128, 268445696,
    20496, 134225952, 16842784, 8552448, 2424832, 1703936, 604241920, 545521664, 84017152,
    41943296, 5308480, 136347648, 272630784, 539492352, 285229056, 167776256, 68681728
  ]

theorem valid : data.Valid where
  reversing := by decide +kernel
  loopless := by decide +kernel
  inverse := by decide +kernel
  at_vertex := by decide +kernel
  turns_at_vertex := by decide +kernel
  reaches := by decide +kernel

def map := data.ribbon valid

def word (face : Fin 3 ⊕ Fin 15) : List (Fin 92) :=
  match face with
  | .inl i => (#[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12], [13, 14, 15, 16]] : Array (List (Fin 92))).getD i.val []
  | .inr i => (#[
    [17, 18, 19, 20, 21], [22, 23, 24, 25, 26], [27, 28, 29, 30, 31], [32, 33, 34, 35, 36],
    [37, 38, 39, 40, 41], [42, 43, 44, 45, 46], [47, 48, 49, 50, 51], [52, 53, 54, 55, 56],
    [57, 58, 59, 60, 61], [62, 63, 64, 65, 66], [67, 68, 69, 70, 71], [72, 73, 74, 75, 76],
    [77, 78, 79, 80, 81], [82, 83, 84, 85, 86], [87, 88, 89, 90, 91]
  ] : Array (List (Fin 92))).getD i.val []

def owner (a : Fin 92) : Fin 3 ⊕ Fin 15 :=
  let label := (#[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5,
    5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11,
    11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15,
    16, 16, 16, 16, 16, 17, 17, 17, 17, 17
  ] : Array ℕ).getD a.val 0
  if label < 3 then .inl (Fin.ofNat 3 label) else .inr (Fin.ofNat 15 (label - 3))

def socket : Socket map :=
  data.socket valid 29 ![0, 10, 13]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def faces : SocketFaces socket (Fin 15) where
  book := data.faces valid word owner (by decide +kernel) (by decide +kernel) (by decide +kernel)
  front := by decide +kernel
  spin := by decide +kernel

theorem boundary_length : (faces.book.word (.inl 0)).length = 10 := rfl
theorem triangle_length : (faces.book.word (.inl 1)).length = 3 := rfl
theorem quad_length : (faces.book.word (.inl 2)).length = 4 := rfl

theorem pentagons (f : Fin 15) : (faces.book.word (.inr f)).length = 5 := by
  revert f
  decide +kernel

theorem mask_edges : ∀ x y : Fin 30, (data.mask x.val).testBit y.val = true →
    data.tail (data.edgeDart x y) = x ∧ data.tail (data.rev (data.edgeDart x y)) = y := by
  decide +kernel

theorem row0 : Certificate.row data.mask 30 4 0 = true := by decide +kernel
theorem row1 : Certificate.row data.mask 30 4 1 = true := by decide +kernel
theorem row2 : Certificate.row data.mask 30 4 2 = true := by decide +kernel
theorem row3 : Certificate.row data.mask 30 4 3 = true := by decide +kernel
theorem row4 : Certificate.row data.mask 30 4 4 = true := by decide +kernel
theorem row5 : Certificate.row data.mask 30 4 5 = true := by decide +kernel
theorem row6 : Certificate.row data.mask 30 4 6 = true := by decide +kernel
theorem row7 : Certificate.row data.mask 30 4 7 = true := by decide +kernel
theorem row8 : Certificate.row data.mask 30 4 8 = true := by decide +kernel
theorem row9 : Certificate.row data.mask 30 4 9 = true := by decide +kernel
theorem row10 : Certificate.row data.mask 30 4 10 = true := by decide +kernel
theorem row11 : Certificate.row data.mask 30 4 11 = true := by decide +kernel
theorem row12 : Certificate.row data.mask 30 4 12 = true := by decide +kernel
theorem row13 : Certificate.row data.mask 30 4 13 = true := by decide +kernel
theorem row14 : Certificate.row data.mask 30 4 14 = true := by decide +kernel
theorem row15 : Certificate.row data.mask 30 4 15 = true := by decide +kernel
theorem row16 : Certificate.row data.mask 30 4 16 = true := by decide +kernel
theorem row17 : Certificate.row data.mask 30 4 17 = true := by decide +kernel
theorem row18 : Certificate.row data.mask 30 4 18 = true := by decide +kernel
theorem row19 : Certificate.row data.mask 30 4 19 = true := by decide +kernel
theorem row20 : Certificate.row data.mask 30 4 20 = true := by decide +kernel
theorem row21 : Certificate.row data.mask 30 4 21 = true := by decide +kernel
theorem row22 : Certificate.row data.mask 30 4 22 = true := by decide +kernel
theorem row23 : Certificate.row data.mask 30 4 23 = true := by decide +kernel
theorem row24 : Certificate.row data.mask 30 4 24 = true := by decide +kernel
theorem row25 : Certificate.row data.mask 30 4 25 = true := by decide +kernel
theorem row26 : Certificate.row data.mask 30 4 26 = true := by decide +kernel
theorem row27 : Certificate.row data.mask 30 4 27 = true := by decide +kernel
theorem row28 : Certificate.row data.mask 30 4 28 = true := by decide +kernel
theorem row29 : Certificate.row data.mask 30 4 29 = true := by decide +kernel
theorem row30 : Certificate.row data.mask 30 4 30 = true := by decide +kernel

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
  · exact row29
  · exact row30
  )

/-- The cap as a piece of the strip construction. -/
def piece : Piece 10 (10 + 5) where
  V := Fin 30
  D := Fin 92
  F := Fin 15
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

theorem cinv_eq : cinv map (word (.inl 0)) = (1, 1) := by decide +kernel

theorem piece_inv : pieceInv piece = (1, 1) :=
  (rinv_eq_cinv map (word (.inl 0))).trans cinv_eq

theorem clean_table : ∀ x, (Finset.univ.filter fun e => map.tail e = x).card = 4 →
    ¬ ∃ d, map.tail d = x ∧ map.tail (map.rev d) = 29 := by
  decide +kernel

theorem piece_clean : PieceClean piece := (clean_iff map _).mpr clean_table

end Pentagulation.Six.Cap41
