import Pentagulation.PentagulationStripTables
import Pentagulation.PentagulationStripFaces

/-!
# Prism piece of the pentagulation strip

Vertex and dart labels come from cutting an enumerated class 7 seed for the
problem in arXiv:2412.09161 at the two separating triangles. Face lists
are given as directed darts, starting at the socket on the first three faces.
The adjacency masks and the inverse incidence table are checked against
those same darts.
-/

namespace Pentagulation.Strip.Prism

open Function

def data : Tables 6 18 where
  tails := #[4, 3, 5, 2, 4, 2, 1, 4, 1, 0, 3, 0, 5, 3, 1, 2, 5, 0]
  reverses := #[10, 12, 15, 4, 3, 14, 7, 6, 17, 13, 0, 16, 1, 9, 5, 2, 11, 8]
  turns := #[7, 13, 16, 5, 0, 15, 8, 4, 14, 11, 1, 17, 2, 10, 6, 3, 12, 9]
  atVertex := #[9, 6, 3, 1, 0, 2]
  atEdge := #[0xb0009001100, 0x6000e0008, 0xf0300000500, 0x10a0000000d, 0x40700, 0xc020010]
  neighbors := #[42, 21, 50, 49, 14, 13]

private theorem valid : data.Valid where
  reversing := by decide +kernel
  loopless := by decide +kernel
  inverse := by decide +kernel
  at_vertex := by decide +kernel
  turns_at_vertex := by decide +kernel
  reaches := by decide +kernel

def map := data.ribbon valid

private def word (face : Fin 3 ⊕ Fin 2) : List (Fin 18) :=
  match face with
  | .inl i => (#[[0, 1, 2, 3], [4, 5, 6], [7, 8, 9, 10]] : Array (List (Fin 18))).getD i.val []
  | .inr i => (#[[11, 12, 13], [14, 15, 16, 17]] : Array (List (Fin 18))).getD i.val []

private def owner (a : Fin 18) : Fin 3 ⊕ Fin 2 :=
  let label := (#[0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4] : Array ℕ).getD a.val 0
  if label < 3 then .inl (Fin.ofNat 3 label) else .inr (Fin.ofNat 2 (label - 3))

def socket : Socket map :=
  data.socket valid 4 ![0, 4, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def faces : SocketFaces socket (Fin 2) where
  book := data.faces valid word owner (by decide +kernel) (by decide +kernel) (by decide +kernel)
  front := by decide +kernel
  spin := by decide +kernel

theorem boundary_length : (faces.book.word (.inl 0)).length = 4 := rfl
theorem triangle_length : (faces.book.word (.inl 1)).length = 3 := rfl
theorem quad_length : (faces.book.word (.inl 2)).length = 4 := rfl

private theorem mask_edges : ∀ x y : Fin 6, (data.mask x.val).testBit y.val = true →
    data.tail (data.edgeDart x y) = x ∧ data.tail (data.rev (data.edgeDart x y)) = y := by
  decide +kernel

private theorem row0 : Certificate.row data.mask 6 2 0 = true := by decide +kernel
private theorem row1 : Certificate.row data.mask 6 2 1 = true := by decide +kernel
private theorem row2 : Certificate.row data.mask 6 2 2 = true := by decide +kernel
private theorem row3 : Certificate.row data.mask 6 2 3 = true := by decide +kernel
private theorem row4 : Certificate.row data.mask 6 2 4 = true := by decide +kernel
private theorem row5 : Certificate.row data.mask 6 2 5 = true := by decide +kernel
private theorem row6 : Certificate.row data.mask 6 2 6 = true := by decide +kernel

theorem robust : Robust map.graph := data.robust valid (by decide +kernel) mask_edges 2 (by
  intro a
  fin_cases a
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  )

def otherSocket : Socket map :=
  data.socket valid 5 ![2, 12, 16]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem distinct_sockets : otherSocket.vertex ≠ socket.vertex := by decide +kernel

theorem other_spin (i : Fin 3) :
    map.rotate (otherSocket.port (finRotate 3 i)) = otherSocket.port i := by
  revert i
  decide +kernel

theorem other_mem_boundary : otherSocket.port 0 ∈ faces.book.word (.inl 0) := by decide +kernel
theorem other_mem_triangle : otherSocket.port 1 ∈ faces.book.word (.inr 0) := by decide +kernel
theorem other_mem_quad : otherSocket.port 2 ∈ faces.book.word (.inr 1) := by decide +kernel
theorem other_triangle_length : (faces.book.word (.inr 0)).length = 3 := rfl
theorem other_quad_length : (faces.book.word (.inr 1)).length = 4 := rfl

end Pentagulation.Strip.Prism
