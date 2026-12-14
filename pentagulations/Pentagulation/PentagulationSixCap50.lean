import Pentagulation.PentagulationStripTables
import Pentagulation.PentagulationSixJoin

/-!
# Cap piece Cap50: cap C5 with its shortest strip

Generated from the cap-and-strip description of the minimum pentagulations
(caps C3, C4, C5): the dual disk is cut at a separating triangle of the strip,
which is a three-edge cut of the pentagulation. Face lists are directed darts,
starting at the socket on the first three faces. The checks are the same as
for the pieces in `PentagulationStrip*`, plus the invariant of
`PentagulationSixBasic` and the absence of degree-four vertices next to the
socket.
-/

namespace Pentagulation.Six.Cap50

open Function Strip

def data : Tables 26 80 where
  tails := #[
    25, 20, 22, 19, 21, 24, 23, 18, 25, 18, 17, 25, 17, 16, 20, 15, 23, 14, 5, 6, 6, 22, 20, 16,
    15, 15, 16, 17, 18, 23, 6, 7, 8, 19, 22, 8, 9, 10, 21, 19, 10, 11, 12, 24, 21, 23, 24, 12,
    13, 14, 14, 13, 4, 0, 5, 5, 0, 1, 7, 6, 7, 1, 2, 9, 8, 9, 2, 3, 11, 10, 11, 3, 4, 13, 12, 4,
    3, 2, 1, 0
  ]
  reverses := #[
    14, 21, 33, 38, 43, 45, 28, 8, 7, 27, 11, 10, 26, 22, 0, 29, 49, 54, 59, 24, 34, 1, 13, 25,
    19, 23, 12, 9, 6, 15, 58, 64, 39, 2, 20, 63, 69, 44, 3, 32, 68, 74, 46, 4, 37, 5, 42, 73, 50,
    16, 48, 72, 79, 55, 17, 53, 78, 60, 30, 18, 57, 77, 65, 35, 31, 62, 76, 70, 40, 36, 67, 75,
    51, 47, 41, 71, 66, 61, 56, 52
  ]
  turns := #[
    11, 22, 34, 39, 44, 46, 29, 9, 0, 28, 12, 8, 27, 23, 1, 25, 45, 50, 55, 20, 30, 2, 14, 26,
    15, 24, 13, 10, 7, 16, 59, 60, 35, 3, 21, 64, 65, 40, 4, 33, 69, 70, 47, 5, 38, 6, 43, 74,
    51, 17, 49, 73, 75, 56, 18, 54, 79, 61, 31, 19, 58, 78, 66, 36, 32, 63, 77, 71, 41, 37, 68,
    76, 52, 48, 42, 72, 67, 62, 57, 53
  ]
  atVertex := #[
    53, 57, 62, 67, 52, 18, 19, 31, 32, 36, 37, 41, 42, 48, 17, 15, 13, 10, 7, 3, 1, 4, 2, 6, 5,
    0
  ]
  atEdge := #[
    0x354f00003800, 0x39000000003d004e, 0x3e000000000042004d00, 0x4300000000000047004c0000,
    0x480000000000000000004b000034, 0x360000000000000012000000000037,
    0x1400000000000013000000000000001e003b0000000000, 0x1f003a000000003c00,
    0x2000000000000000000023004000000000000000, 0x24003f0000000000410000,
    0x25000000000000000000280045000000000000000000, 0x29004400000000000046000000,
    0x2a000000000000000000002f004a0000000000000000000000, 0x300049000000000000003300000000,
    0x310000000000000000003200000000000000110000000000,
    0xf0000000000001900000000000000000018000000000000,
    0xd00001a0017000000000000000000000000000000,
    0xa0000000000001b000c00000000000000000000000000000000,
    0x7001c0000000000090000000000000000000000000000000000,
    0x2103000000000000000000000000270000000000000000,
    0xe00000100000000001600000000000000000000000000000000,
    0x4000000002600000000000000002c00000000000000000000,
    0x150200000000000000000000000022000000000000,
    0x2d00000000000600001d100000000000000000000000000000,
    0x5002b00000000000000002e000000000000000000000000, 0x80b0000000000000000000000000000000000
  ]
  neighbors := #[
    50, 133, 522, 2068, 8201, 16449, 4227232, 322, 524928, 1284, 2099712, 5128, 16787456, 20496,
    8396832, 8454208, 1212416, 33882112, 42074112, 6291712, 37814272, 17302528, 1572928,
    17088512, 10489856, 1441792
  ]

theorem valid : data.Valid where
  reversing := by decide +kernel
  loopless := by decide +kernel
  inverse := by decide +kernel
  at_vertex := by decide +kernel
  turns_at_vertex := by decide +kernel
  reaches := by decide +kernel

def map := data.ribbon valid

def word (face : Fin 3 ⊕ Fin 13) : List (Fin 80) :=
  match face with
  | .inl i => (#[[0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10], [11, 12, 13, 14]] : Array (List (Fin 80))).getD i.val []
  | .inr i => (#[
    [15, 16, 17, 18, 19], [20, 21, 22, 23, 24], [25, 26, 27, 28, 29], [30, 31, 32, 33, 34],
    [35, 36, 37, 38, 39], [40, 41, 42, 43, 44], [45, 46, 47, 48, 49], [50, 51, 52, 53, 54],
    [55, 56, 57, 58, 59], [60, 61, 62, 63, 64], [65, 66, 67, 68, 69], [70, 71, 72, 73, 74],
    [75, 76, 77, 78, 79]
  ] : Array (List (Fin 80))).getD i.val []

def owner (a : Fin 80) : Fin 3 ⊕ Fin 13 :=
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

theorem mask_edges : ∀ x y : Fin 26, (data.mask x.val).testBit y.val = true →
    data.tail (data.edgeDart x y) = x ∧ data.tail (data.rev (data.edgeDart x y)) = y := by
  decide +kernel

theorem row0 : Certificate.row data.mask 26 4 0 = true := by decide +kernel
theorem row1 : Certificate.row data.mask 26 4 1 = true := by decide +kernel
theorem row2 : Certificate.row data.mask 26 4 2 = true := by decide +kernel
theorem row3 : Certificate.row data.mask 26 4 3 = true := by decide +kernel
theorem row4 : Certificate.row data.mask 26 4 4 = true := by decide +kernel
theorem row5 : Certificate.row data.mask 26 4 5 = true := by decide +kernel
theorem row6 : Certificate.row data.mask 26 4 6 = true := by decide +kernel
theorem row7 : Certificate.row data.mask 26 4 7 = true := by decide +kernel
theorem row8 : Certificate.row data.mask 26 4 8 = true := by decide +kernel
theorem row9 : Certificate.row data.mask 26 4 9 = true := by decide +kernel
theorem row10 : Certificate.row data.mask 26 4 10 = true := by decide +kernel
theorem row11 : Certificate.row data.mask 26 4 11 = true := by decide +kernel
theorem row12 : Certificate.row data.mask 26 4 12 = true := by decide +kernel
theorem row13 : Certificate.row data.mask 26 4 13 = true := by decide +kernel
theorem row14 : Certificate.row data.mask 26 4 14 = true := by decide +kernel
theorem row15 : Certificate.row data.mask 26 4 15 = true := by decide +kernel
theorem row16 : Certificate.row data.mask 26 4 16 = true := by decide +kernel
theorem row17 : Certificate.row data.mask 26 4 17 = true := by decide +kernel
theorem row18 : Certificate.row data.mask 26 4 18 = true := by decide +kernel
theorem row19 : Certificate.row data.mask 26 4 19 = true := by decide +kernel
theorem row20 : Certificate.row data.mask 26 4 20 = true := by decide +kernel
theorem row21 : Certificate.row data.mask 26 4 21 = true := by decide +kernel
theorem row22 : Certificate.row data.mask 26 4 22 = true := by decide +kernel
theorem row23 : Certificate.row data.mask 26 4 23 = true := by decide +kernel
theorem row24 : Certificate.row data.mask 26 4 24 = true := by decide +kernel
theorem row25 : Certificate.row data.mask 26 4 25 = true := by decide +kernel
theorem row26 : Certificate.row data.mask 26 4 26 = true := by decide +kernel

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

/-- The cap as a piece of the strip construction. -/
def piece : Piece 8 (8 + 5) where
  V := Fin 26
  D := Fin 80
  F := Fin 13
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
    ¬ ∃ d, map.tail d = x ∧ map.tail (map.rev d) = 25 := by
  decide +kernel

theorem piece_clean : PieceClean piece := (clean_iff map _).mpr clean_table

end Pentagulation.Six.Cap50
