import Pentagulation.PentagulationStripTables
import Pentagulation.PentagulationSixJoin

/-!
# Cap piece Cap30: cap C3 with its shortest strip

Generated from the cap-and-strip description of the minimum pentagulations
(caps C3, C4, C5): the dual disk is cut at a separating triangle of the strip,
which is a three-edge cut of the pentagulation. Face lists are directed darts,
starting at the socket on the first three faces. The checks are the same as
for the pieces in `PentagulationStrip*`, plus the invariant of
`PentagulationSixBasic` and the absence of degree-four vertices next to the
socket.
-/

namespace Pentagulation.Six.Cap30

open Function Strip

def data : Tables 28 86 where
  tails := #[
    27, 23, 22, 26, 25, 21, 24, 19, 20, 27, 20, 18, 27, 18, 5, 23, 18, 20, 19, 17, 5, 5, 6, 7,
    22, 23, 7, 8, 9, 26, 22, 9, 10, 11, 25, 26, 11, 12, 13, 21, 25, 13, 14, 15, 24, 21, 19, 24,
    15, 16, 17, 17, 16, 4, 6, 5, 6, 4, 0, 8, 7, 8, 0, 1, 10, 9, 10, 1, 2, 12, 11, 12, 2, 3, 14,
    13, 14, 3, 4, 16, 15, 4, 3, 2, 1, 0
  ]
  reverses := #[
    15, 24, 29, 34, 39, 44, 46, 17, 9, 8, 16, 12, 11, 20, 25, 0, 10, 7, 50, 55, 13, 54, 60, 30,
    1, 14, 59, 65, 35, 2, 23, 64, 70, 40, 3, 28, 69, 75, 45, 4, 33, 74, 80, 47, 5, 38, 6, 43, 79,
    51, 18, 49, 78, 56, 21, 19, 53, 85, 61, 26, 22, 58, 84, 66, 31, 27, 63, 83, 71, 36, 32, 68,
    82, 76, 41, 37, 73, 81, 52, 48, 42, 77, 72, 67, 62, 57
  ]
  turns := #[
    12, 25, 30, 35, 40, 45, 47, 18, 10, 0, 17, 13, 9, 16, 21, 1, 11, 8, 46, 51, 14, 55, 56, 26,
    2, 15, 60, 61, 31, 3, 24, 65, 66, 36, 4, 29, 70, 71, 41, 5, 34, 75, 76, 48, 6, 39, 7, 44, 80,
    52, 19, 50, 79, 57, 22, 20, 54, 81, 62, 27, 23, 59, 85, 67, 32, 28, 64, 84, 72, 37, 33, 69,
    83, 77, 42, 38, 74, 82, 53, 49, 43, 78, 73, 68, 63, 58
  ]
  atVertex := #[
    58, 63, 68, 73, 53, 14, 22, 23, 27, 28, 32, 33, 37, 38, 42, 43, 49, 19, 11, 7, 8, 5, 2, 1, 6,
    4, 3, 0
  ]
  atEdge := #[
    0x3a0000005500003e00, 0x3f00000000000000430054, 0x44000000000000000048005300,
    0x490000000000000000004d00520000, 0x4e00000000000000000035000051000039,
    0xe0000000014370000000000000000000015000000000000, 0x1600363800000000,
    0x17000000000000000000000000001a003c000000000000, 0x1b003b0000000000003d,
    0x1c0000000000000000000000000000001f00410000000000000000, 0x200040000000000000004200,
    0x2100000000000000000000000024004600000000000000000000, 0x2500450000000000000000470000,
    0x2600000000000029004b000000000000000000000000, 0x2a004a0000000000000000004c000000,
    0x2b000000000000003000500000000000000000000000000000, 0x31004f000000000000000000003400000000,
    0x3200003300000000000000000000130000000000,
    0xb0000000000001000000000000000000000000000000d0000000000,
    0x2e000000070000120000000000000000000000000000000000,
    0x800000000000000110a000000000000000000000000000000000000,
    0x2705000000000000000000002d00000000000000000000000000,
    0x20000180000000000000000000000000000001e00000000000000,
    0xf000000000100000000000000000000000000000000190000000000,
    0x2c00060000002f000000000000000000000000000000,
    0x220000000004000000000000000000280000000000000000000000,
    0x300001d00000000000000000000000023000000000000000000,
    0x9000c000000000000000000000000000000000000
  ]
  neighbors := #[
    274, 1029, 4106, 16404, 65609, 8781888, 176, 4194624, 641, 67110144, 2562, 33559552, 10244,
    2117632, 40968, 16859136, 163856, 589856, 135266336, 17956864, 135004160, 50339840, 75497600,
    138412064, 2654208, 69208064, 37749248, 9699328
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

theorem row0 : Certificate.row data.mask 28 3 0 = true := by decide +kernel
theorem row1 : Certificate.row data.mask 28 3 1 = true := by decide +kernel
theorem row2 : Certificate.row data.mask 28 3 2 = true := by decide +kernel
theorem row3 : Certificate.row data.mask 28 3 3 = true := by decide +kernel
theorem row4 : Certificate.row data.mask 28 3 4 = true := by decide +kernel
theorem row5 : Certificate.row data.mask 28 3 5 = true := by decide +kernel
theorem row6 : Certificate.row data.mask 28 3 6 = true := by decide +kernel
theorem row7 : Certificate.row data.mask 28 3 7 = true := by decide +kernel
theorem row8 : Certificate.row data.mask 28 3 8 = true := by decide +kernel
theorem row9 : Certificate.row data.mask 28 3 9 = true := by decide +kernel
theorem row10 : Certificate.row data.mask 28 3 10 = true := by decide +kernel
theorem row11 : Certificate.row data.mask 28 3 11 = true := by decide +kernel
theorem row12 : Certificate.row data.mask 28 3 12 = true := by decide +kernel
theorem row13 : Certificate.row data.mask 28 3 13 = true := by decide +kernel
theorem row14 : Certificate.row data.mask 28 3 14 = true := by decide +kernel
theorem row15 : Certificate.row data.mask 28 3 15 = true := by decide +kernel
theorem row16 : Certificate.row data.mask 28 3 16 = true := by decide +kernel
theorem row17 : Certificate.row data.mask 28 3 17 = true := by decide +kernel
theorem row18 : Certificate.row data.mask 28 3 18 = true := by decide +kernel
theorem row19 : Certificate.row data.mask 28 3 19 = true := by decide +kernel
theorem row20 : Certificate.row data.mask 28 3 20 = true := by decide +kernel
theorem row21 : Certificate.row data.mask 28 3 21 = true := by decide +kernel
theorem row22 : Certificate.row data.mask 28 3 22 = true := by decide +kernel
theorem row23 : Certificate.row data.mask 28 3 23 = true := by decide +kernel
theorem row24 : Certificate.row data.mask 28 3 24 = true := by decide +kernel
theorem row25 : Certificate.row data.mask 28 3 25 = true := by decide +kernel
theorem row26 : Certificate.row data.mask 28 3 26 = true := by decide +kernel
theorem row27 : Certificate.row data.mask 28 3 27 = true := by decide +kernel
theorem row28 : Certificate.row data.mask 28 3 28 = true := by decide +kernel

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

theorem cinv_eq : cinv map (word (.inl 0)) = (0, 1) := by decide +kernel

theorem piece_inv : pieceInv piece = (0, 1) :=
  (rinv_eq_cinv map (word (.inl 0))).trans cinv_eq

theorem clean_table : ∀ x, (Finset.univ.filter fun e => map.tail e = x).card = 4 →
    ¬ ∃ d, map.tail d = x ∧ map.tail (map.rev d) = 27 := by
  decide +kernel

theorem piece_clean : PieceClean piece := (clean_iff map _).mpr clean_table

end Pentagulation.Six.Cap30
