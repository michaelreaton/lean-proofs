import Pentagulation.PentagulationStripTables
import Pentagulation.PentagulationSixJoin

/-!
# Cap piece Cap31: cap C3 with one more strip

Generated from the cap-and-strip description of the minimum pentagulations
(caps C3, C4, C5): the dual disk is cut at a separating triangle of the strip,
which is a three-edge cut of the pentagulation. Face lists are directed darts,
starting at the socket on the first three faces. The checks are the same as
for the pieces in `PentagulationStrip*`, plus the invariant of
`PentagulationSixBasic` and the absence of degree-four vertices next to the
socket.
-/

namespace Pentagulation.Six.Cap31

open Function Strip

def data : Tables 30 92 where
  tails := #[
    29, 22, 25, 26, 24, 28, 23, 20, 27, 21, 29, 21, 19, 29, 19, 18, 22, 5, 17, 25, 22, 18, 18,
    19, 21, 27, 5, 27, 20, 7, 6, 5, 20, 23, 9, 8, 7, 23, 28, 11, 10, 9, 28, 24, 13, 12, 11, 24,
    26, 15, 14, 13, 17, 16, 15, 26, 25, 5, 6, 4, 16, 17, 7, 8, 0, 4, 6, 9, 10, 1, 0, 8, 11, 12,
    2, 1, 10, 13, 14, 3, 2, 12, 15, 16, 4, 3, 14, 0, 1, 2, 3, 4
  ]
  reverses := #[
    16, 19, 55, 47, 42, 37, 32, 27, 24, 10, 9, 23, 13, 12, 22, 20, 0, 61, 56, 1, 15, 26, 14, 11,
    8, 31, 21, 7, 36, 66, 57, 25, 6, 41, 71, 62, 28, 5, 46, 76, 67, 33, 4, 51, 81, 72, 38, 3, 54,
    86, 77, 43, 60, 82, 48, 2, 18, 30, 65, 83, 52, 17, 35, 70, 91, 58, 29, 40, 75, 87, 63, 34,
    45, 80, 88, 68, 39, 50, 85, 89, 73, 44, 53, 59, 90, 78, 49, 69, 74, 79, 84, 64
  ]
  turns := #[
    13, 20, 56, 48, 43, 38, 33, 28, 25, 11, 0, 24, 14, 10, 23, 21, 1, 57, 52, 2, 16, 22, 15, 12,
    9, 27, 17, 8, 32, 62, 58, 26, 7, 37, 67, 63, 29, 6, 42, 72, 68, 34, 5, 47, 77, 73, 39, 4, 55,
    82, 78, 44, 61, 83, 49, 3, 19, 31, 66, 84, 53, 18, 36, 71, 87, 59, 30, 41, 76, 88, 64, 35,
    46, 81, 89, 69, 40, 51, 86, 90, 74, 45, 54, 60, 91, 79, 50, 70, 75, 80, 85, 65
  ]
  atVertex := #[
    64, 69, 74, 79, 59, 17, 30, 29, 35, 34, 40, 39, 45, 44, 50, 49, 53, 18, 15, 12, 7, 9, 1, 6,
    4, 2, 3, 8, 5, 0
  ]
  atEdge := #[
    0x460000004000005700, 0x4b00000000000000580045, 0x50000000000000000059004a00,
    0x550000000000000000005a004f0000, 0x3b0000000000000000004100005400005b,
    0x1f00000000000000001a110000000000000000000039000000000000, 0x42001e3a00000000,
    0x2400000000000000000000003e001d000000000000, 0x4700230000000000003f,
    0x290000000000000000000000004300220000000000000000, 0x4c0028000000000000004400,
    0x2e00000000000000000000000000000048002700000000000000000000, 0x51002d0000000000000000490000,
    0x330000000000000000004d002c000000000000000000000000, 0x5600320000000000000000004e000000,
    0x360000000000000000005200310000000000000000000000000000,
    0x3c0035000000000000000000005300000000,
    0x12000000000000000034000000000000000000003d0000000000,
    0xf00001600000000000000000000000000150000000000,
    0xc000000000000001700000e000000000000000000000000000000000000,
    0x7000000200000000000000000000000000000001c00000000000000,
    0x90018000000000000000b00000000000000000000000000000000000000,
    0x100000000100000000000014000000000000000000000000000000000000,
    0x2500000000000000060000000000000000000021000000000000000000,
    0x4002f0000000000000000000000002b00000000000000000000000000,
    0x20000001300000000380000000000000000000000000000000000,
    0x3703000000000000000030000000000000000000000000000000,
    0x81b0000000000000000000000000000190000000000,
    0x2a050000000000000000000000260000000000000000000000,
    0xa000d00000000000000000000000000000000000000
  ]
  neighbors := #[
    274, 1029, 4106, 16404, 65609, 134611008, 176, 1048896, 641, 8389888, 2562, 268440576, 10244,
    16797696, 40968, 67190784, 163856, 33620000, 4718624, 539230208, 142606464, 671612928,
    570687488, 269484544, 335552512, 71434240, 50364416, 3145760, 25167872, 6815744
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

theorem row0 : Certificate.row data.mask 30 3 0 = true := by decide +kernel
theorem row1 : Certificate.row data.mask 30 3 1 = true := by decide +kernel
theorem row2 : Certificate.row data.mask 30 3 2 = true := by decide +kernel
theorem row3 : Certificate.row data.mask 30 3 3 = true := by decide +kernel
theorem row4 : Certificate.row data.mask 30 3 4 = true := by decide +kernel
theorem row5 : Certificate.row data.mask 30 3 5 = true := by decide +kernel
theorem row6 : Certificate.row data.mask 30 3 6 = true := by decide +kernel
theorem row7 : Certificate.row data.mask 30 3 7 = true := by decide +kernel
theorem row8 : Certificate.row data.mask 30 3 8 = true := by decide +kernel
theorem row9 : Certificate.row data.mask 30 3 9 = true := by decide +kernel
theorem row10 : Certificate.row data.mask 30 3 10 = true := by decide +kernel
theorem row11 : Certificate.row data.mask 30 3 11 = true := by decide +kernel
theorem row12 : Certificate.row data.mask 30 3 12 = true := by decide +kernel
theorem row13 : Certificate.row data.mask 30 3 13 = true := by decide +kernel
theorem row14 : Certificate.row data.mask 30 3 14 = true := by decide +kernel
theorem row15 : Certificate.row data.mask 30 3 15 = true := by decide +kernel
theorem row16 : Certificate.row data.mask 30 3 16 = true := by decide +kernel
theorem row17 : Certificate.row data.mask 30 3 17 = true := by decide +kernel
theorem row18 : Certificate.row data.mask 30 3 18 = true := by decide +kernel
theorem row19 : Certificate.row data.mask 30 3 19 = true := by decide +kernel
theorem row20 : Certificate.row data.mask 30 3 20 = true := by decide +kernel
theorem row21 : Certificate.row data.mask 30 3 21 = true := by decide +kernel
theorem row22 : Certificate.row data.mask 30 3 22 = true := by decide +kernel
theorem row23 : Certificate.row data.mask 30 3 23 = true := by decide +kernel
theorem row24 : Certificate.row data.mask 30 3 24 = true := by decide +kernel
theorem row25 : Certificate.row data.mask 30 3 25 = true := by decide +kernel
theorem row26 : Certificate.row data.mask 30 3 26 = true := by decide +kernel
theorem row27 : Certificate.row data.mask 30 3 27 = true := by decide +kernel
theorem row28 : Certificate.row data.mask 30 3 28 = true := by decide +kernel
theorem row29 : Certificate.row data.mask 30 3 29 = true := by decide +kernel
theorem row30 : Certificate.row data.mask 30 3 30 = true := by decide +kernel

theorem robust : Robust map.graph := data.robust valid (by decide +kernel) mask_edges 3 (by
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

theorem cinv_eq : cinv map (word (.inl 0)) = (0, 1) := by decide +kernel

theorem piece_inv : pieceInv piece = (0, 1) :=
  (rinv_eq_cinv map (word (.inl 0))).trans cinv_eq

theorem clean_table : ∀ x, (Finset.univ.filter fun e => map.tail e = x).card = 4 →
    ¬ ∃ d, map.tail d = x ∧ map.tail (map.rev d) = 29 := by
  decide +kernel

theorem piece_clean : PieceClean piece := (clean_iff map _).mpr clean_table

end Pentagulation.Six.Cap31
