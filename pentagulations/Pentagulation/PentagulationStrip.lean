import Pentagulation.PentagulationStripConnectivity
import Pentagulation.PentagulationStripPrism
import Pentagulation.PentagulationStripLeftCap
import Pentagulation.PentagulationStripOddCap
import Pentagulation.PentagulationStripEvenCap

/-!
# A pentagulation with fourteen more pentagons than boundary edges

The two separating triangles in the dual strip give three-edge joins in
the primal map. Between the caps, each triangular prism contributes four
vertices, two boundary edges, and two pentagons. The two right caps give
the two parities.
-/

namespace Pentagulation.Strip

open SocketFaces

/-- A cap or a strip with a cap at one end. Three marked faces at the socket
have lengths `n`, three, and four. The other `m` faces are pentagons. -/
structure Piece (n m : ℕ) where
  V : Type
  D : Type
  F : Type
  [finiteV : Fintype V]
  [decV : DecidableEq V]
  [finiteF : Fintype F]
  map : Ribbon V D
  socket : Socket map
  faces : SocketFaces socket F
  robust : Robust map.graph
  count : Fintype.card F = m
  euler : 2 * Fintype.card V = n + 3 * m + 5
  boundary_min : 3 ≤ n
  boundary : (faces.book.word (.inl 0)).length = n
  triangle : (faces.book.word (.inl 1)).length = 3
  quad : (faces.book.word (.inl 2)).length = 4
  pentagons : ∀ f, (faces.book.word (.inr f)).length = 5

attribute [instance] Piece.finiteV Piece.decV Piece.finiteF

namespace Piece

variable {n m a b : ℕ}

/-- A socket of the right piece distinct from the one used in the join survives. -/
private def nextSocket {V D W E : Type} {R : Ribbon V D} {T : Ribbon W E}
    (s : Socket R) (t u : Socket T) (h : u.vertex ≠ t.vertex) :
    Socket (s.sew t portPair) where
  vertex := .inr ⟨u.vertex, h⟩
  port :=
    ⟨fun i => .inr ⟨u.port i, (u.port_tail i).symm ▸ h⟩,
      fun _ _ he => u.port.injective (congrArg Subtype.val (Sum.inr.inj he))⟩
  port_tail i := congrArg Sum.inr (Subtype.ext (u.port_tail i))
  complete := by
    rintro (d | d) hd
    · contradiction
    · obtain ⟨i, hi⟩ := u.complete d.val (congrArg Subtype.val (Sum.inr.inj hd))
      exact ⟨i, congrArg Sum.inr (Subtype.ext hi)⟩

/-- Exchange the two completed socket faces with the two new socket faces. -/
private def shiftIndex (F : Type) : (Fin 3 ⊕ (F ⊕ Fin 2)) ≃ (Fin 3 ⊕ (F ⊕ Fin 2)) :=
  let shift : Fin 3 ⊕ (F ⊕ Fin 2) → Fin 3 ⊕ (F ⊕ Fin 2)
    | .inl i => Fin.cases (.inl 0) (fun j => .inr (.inr j)) i
    | .inr (.inl f) => .inr (.inl f)
    | .inr (.inr j) => .inl j.succ
  have inv : Function.Involutive shift := by
    rintro (i | (f | j))
    · fin_cases i <;> rfl
    · rfl
    · fin_cases j <;> rfl
  inv.toPerm shift

noncomputable def extend (A : Piece n m) : Piece (n + 2) (m + 2) := by
  let s := A.socket
  let t := Prism.socket
  let B := A.faces.joinFaces Prism.faces
  let u := nextSocket s t Prism.otherSocket Prism.distinct_sockets
  let C := B.reindex (shiftIndex A.F)
  have memb (i : Fin 3) : u.port i ∈ C.word (.inl i) := by
    fin_cases i
    · exact A.faces.join_keeps_right_boundary Prism.faces _ Prism.other_mem_boundary
    · exact A.faces.join_keeps_right_face Prism.faces _ 0 Prism.other_mem_triangle
    · exact A.faces.join_keeps_right_face Prism.faces _ 1 Prism.other_mem_quad
  have spin (i : Fin 3) : (s.sew t portPair).rotate (u.port (finRotate 3 i)) = u.port i :=
    congrArg Sum.inr (Subtype.ext (Prism.other_spin i))
  let H := SocketFaces.normalize C memb spin
  refine
    { V := s.LiveVertex ⊕ t.LiveVertex
      D := s.LiveDart ⊕ t.LiveDart
      F := A.F ⊕ Fin 2
      map := s.sew t portPair
      socket := u
      faces := H.val
      robust := s.sew_robust t portPair A.robust Prism.robust
      count := by simp [A.count]
      euler := ?_
      boundary_min := A.boundary_min.trans (Nat.le_add_right n 2)
      boundary := ?_
      triangle := ?_
      quad := ?_
      pentagons := ?_ }
  · rw [Fintype.card_sum, s.card_live, t.card_live]
    have he := A.euler
    have hv := A.robust.1
    change 3 < Fintype.card A.V at hv
    change 2 * (Fintype.card A.V - 1 + (Fintype.card (Fin 6) - 1)) = _
    simp only [Fintype.card_fin]
    omega
  · rw [H.property]
    change (B.word (.inl 0)).length = _
    rw [join_length_seam, facePair_zero, A.boundary, Prism.boundary_length]
    have := A.boundary_min
    omega
  · rw [H.property]
    change (B.word (.inr (.inr 0))).length = _
    rw [join_length_right, Prism.other_triangle_length]
  · rw [H.property]
    change (B.word (.inr (.inr 1))).length = _
    rw [join_length_right, Prism.other_quad_length]
  · rintro (f | i)
    · rw [H.property]
      change (B.word (.inr (.inl f))).length = _
      rw [join_length_left, A.pentagons]
    · rw [H.property]
      fin_cases i
      · change (B.word (.inl 1)).length = _
        rw [join_length_seam, facePair_one, A.triangle, Prism.quad_length]
      · change (B.word (.inl 2)).length = _
        rw [join_length_seam, facePair_two, A.quad, Prism.triangle_length]

private def closeIndex (F H : Type) : Unit ⊕ (Fin 2 ⊕ (F ⊕ H)) ≃ Fin 3 ⊕ (F ⊕ H) where
  toFun
    | .inl _ => .inl 0
    | .inr (.inl i) => .inl i.succ
    | .inr (.inr k) => .inr k
  invFun
    | .inl i => Fin.cases (.inl ()) (fun j => .inr (.inl j)) i
    | .inr k => .inr (.inr k)
  left_inv := by
    rintro (⟨⟩ | (i | k))
    · rfl
    · fin_cases i <;> rfl
    · rfl
  right_inv := by
    rintro (i | k)
    · fin_cases i <;> rfl
    · rfl

theorem close (A : Piece n m) (B : Piece a b) : Admits (n + a - 2) (m + b + 2) := by
  let s := A.socket
  let t := B.socket
  let C := A.faces.joinFaces B.faces
  have hcard : Fintype.card (Fin 2 ⊕ (A.F ⊕ B.F)) = m + b + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin, A.count, B.count]
    omega
  let e := Fintype.equivFinOfCardEq hcard
  let chart := C.reindex (((Equiv.refl Unit).sumCongr e.symm).trans (closeIndex A.F B.F))
  have hn := A.boundary_min
  have ha := B.boundary_min
  have boundary : (chart.word (.inl ())).length = n + a - 2 := by
    change (C.word (.inl 0)).length = _
    rw [join_length_seam, facePair_zero, A.boundary, B.boundary]
    omega
  have pentagons (f : Fin (m + b + 2)) : (chart.word (.inr f)).length = 5 := by
    change (C.word (closeIndex _ _ (.inr (e.symm f)))).length = _
    generalize e.symm f = g
    rcases g with i | (i | i)
    · fin_cases i
      · change (C.word (.inl 1)).length = _
        rw [join_length_seam, facePair_one, A.triangle, B.quad]
      · change (C.word (.inl 2)).length = _
        rw [join_length_seam, facePair_two, A.quad, B.triangle]
    · exact (join_length_left _ _ i).trans (A.pentagons i)
    · exact (join_length_right _ _ i).trans (B.pentagons i)
  have euler : 2 * Fintype.card (s.LiveVertex ⊕ t.LiveVertex) + 2 * (m + b + 2 + 1)
      = n + a - 2 + 5 * (m + b + 2) + 4 := by
    rw [Fintype.card_sum, s.card_live, t.card_live]
    have h₁ := A.euler
    have h₂ := B.euler
    have h₃ := A.robust.1
    have h₄ := B.robust.1
    omega
  exact ⟨by omega, _, chart.toSphere boundary pentagons euler,
    chart.toSphere_robust boundary pentagons euler (s.sew_robust t portPair A.robust B.robust)⟩

end Piece

private def leftCap : Piece 6 11 where
  V := Fin 22
  D := Fin 68
  F := Fin 11
  map := LeftCap.map
  socket := LeftCap.socket
  faces := LeftCap.faces
  robust := LeftCap.robust
  count := by simp
  euler := by decide
  boundary_min := by decide
  boundary := LeftCap.boundary_length
  triangle := LeftCap.triangle_length
  quad := LeftCap.quad_length
  pentagons := LeftCap.pentagons

private def oddCap : Piece 7 12 where
  V := Fin 24
  D := Fin 74
  F := Fin 12
  map := OddCap.map
  socket := OddCap.socket
  faces := OddCap.faces
  robust := OddCap.robust
  count := by simp
  euler := by decide
  boundary_min := by decide
  boundary := OddCap.boundary_length
  triangle := OddCap.triangle_length
  quad := OddCap.quad_length
  pentagons := OddCap.pentagons

private def evenCap : Piece 8 13 where
  V := Fin 26
  D := Fin 80
  F := Fin 13
  map := EvenCap.map
  socket := EvenCap.socket
  faces := EvenCap.faces
  robust := EvenCap.robust
  count := by simp
  euler := by decide
  boundary_min := by decide
  boundary := EvenCap.boundary_length
  triangle := EvenCap.triangle_length
  quad := EvenCap.quad_length
  pentagons := EvenCap.pentagons

private noncomputable def strip (k : ℕ) : Piece (8 + 2 * k) (13 + 2 * k) := by
  induction k with
  | zero => exact leftCap.extend
  | succ k ih => exact ih.extend

private theorem odd (k : ℕ) : Admits (13 + 2 * k) (13 + 2 * k + 14) := by
  have hn : 8 + 2 * k + 7 - 2 = 13 + 2 * k := by omega
  have hp : 13 + 2 * k + 12 + 2 = 13 + 2 * k + 14 := by omega
  simpa only [hn, hp] using (strip k).close oddCap

private theorem even (k : ℕ) : Admits (14 + 2 * k) (14 + 2 * k + 14) := by
  have hn : 8 + 2 * k + 8 - 2 = 14 + 2 * k := by omega
  have hp : 13 + 2 * k + 13 + 2 = 14 + 2 * k + 14 := by omega
  simpa only [hn, hp] using (strip k).close evenCap

end Strip

/-- The caps and triangular prism strip give the uniform upper bound. -/
theorem admits_add_fourteen (n : ℕ) (hn : 13 ≤ n) : Admits n (n + 14) := by
  let k := (n - 13) / 2
  by_cases h : (n - 13) % 2 = 0
  · have hn' : n = 13 + 2 * k := by dsimp [k]; omega
    rw [hn']
    exact Strip.odd k
  · have hn' : n = 14 + 2 * k := by dsimp [k]; omega
    rw [hn']
    exact Strip.even k

/-- A matching lower bound would make the strip construction optimal. -/
theorem isLeast_add_fourteen_of_lower_bound (n : ℕ) (hn : 13 ≤ n)
    (lower : ∀ p, Admits n p → n + 14 ≤ p) : IsLeast {p | Admits n p} (n + 14) :=
  ⟨admits_add_fourteen n hn, fun p hp => lower p hp⟩

end Pentagulation
