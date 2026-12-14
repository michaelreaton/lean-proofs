import Pentagulation.PentagulationSixGlue

/-!
# Pieces, prism extensions and the closing join

`closeMap A B` is the map that `Strip.Piece.close` proves to exist, returned
as a `PentMap`. Its invariant is the sum of the invariants of the two pieces
when neither has a vertex of degree four next to its socket (`PieceClean`).
Prism extensions change neither the invariant nor cleanliness.

`pairMap A B₀ B₁ n` joins `A`, extended by prisms, to `B₀` or to `B₁` (one
boundary edge longer) according to the parity of `n`. It is the uniform
construction of the six families.
-/

namespace Pentagulation.Six

open Function Strip
open SocketFaces (portPair facePair)

variable {n m a b : ℕ}

/-- The vertices of the marked face of a piece. -/
def pieceBd (A : Piece n m) (x : A.V) : Prop := ∃ d ∈ A.faces.book.word (.inl 0), A.map.tail d = x

/-- The invariant of a piece. -/
noncomputable def pieceInv (A : Piece n m) : ℕ × ℕ := rinv A.map (pieceBd A)

/-- No vertex of degree four is adjacent to the socket. -/
def PieceClean (A : Piece n m) : Prop := Clean A.map A.socket.vertex

/-! ### Computable forms for table pieces -/

section Computable

variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq V]

omit [Fintype V] in
theorem rdeg_eq_card (R : Ribbon V D) (x : V) :
    rdeg R x = (Finset.univ.filter fun e => R.tail e = x).card :=
  (card_filter_eq_natCard _).symm

/-- The invariant as a finite computation. -/
def cinv (R : Ribbon V D) (l : List D) : ℕ × ℕ :=
  ((Finset.univ.filter fun x => (Finset.univ.filter fun e => R.tail e = x).card = 4 ∧
      ∃ d ∈ l, R.tail d = x).card,
   (Finset.univ.filter fun x => (Finset.univ.filter fun e => R.tail e = x).card = 4 ∧
      ¬ (∃ d ∈ l, R.tail d = x) ∧
      ∀ y, (∃ d, R.tail d = x ∧ R.tail (R.rev d) = y) → ¬ ∃ d ∈ l, R.tail d = y).card)

theorem rinv_eq_cinv (R : Ribbon V D) (l : List D) :
    rinv R (fun x => ∃ d ∈ l, R.tail d = x) = cinv R l := by
  unfold rinv cinv
  rw [card_filter_eq_natCard, card_filter_eq_natCard]
  simp only [rdeg_eq_card]
  rfl

omit [Fintype V] in
theorem clean_iff (R : Ribbon V D) (sv : V) :
    Clean R sv ↔ ∀ x, (Finset.univ.filter fun e => R.tail e = x).card = 4 →
      ¬ ∃ d, R.tail d = x ∧ R.tail (R.rev d) = sv := by
  simp only [Clean, rdeg_eq_card]
  rfl

end Computable

/-! ### The prism -/

theorem prism_rdeg (y : Fin 6) : rdeg Prism.map y = 3 := by
  rw [rdeg_eq_card]
  revert y
  decide +kernel

theorem prism_clean (u : Fin 6) : Clean Prism.map u := by
  intro y h
  rw [prism_rdeg] at h
  omega

theorem prism_rinv (B : Fin 6 → Prop) : rinv Prism.map B = 0 := by
  unfold rinv
  have h (y : Fin 6) : rdeg Prism.map y ≠ 4 := by rw [prism_rdeg]; omega
  have e₁ : IsEmpty {x // rdeg Prism.map x = 4 ∧ B x} := ⟨fun x => h _ x.2.1⟩
  have e₂ : IsEmpty {x // rdeg Prism.map x = 4 ∧ ¬ B x ∧
      ∀ y, Prism.map.graph.Adj x y → ¬ B y} := ⟨fun x => h _ x.2.1⟩
  rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  rfl

/-! ### The marked face of a join -/

section JoinBoundary

variable {V D W E F H : Type} {R : Ribbon V D} {T : Ribbon W E} {s : Socket R} {t : Socket T}
variable (A : SocketFaces s F) (B : SocketFaces t H)

theorem join_bd_inl (x : s.LiveVertex) :
    (∃ d ∈ (A.joinFaces B).word (.inl 0), (s.sew t portPair).tail d = .inl x) ↔
      ∃ d ∈ A.book.word (.inl 0), R.tail d = x.val := by
  change (∃ d ∈ (A.body 0).map Sum.inl ++ (B.body (facePair 0)).map Sum.inr,
      (s.sew t portPair).tail d = .inl x) ↔ _
  constructor
  · rintro ⟨d, hd, hx⟩
    rcases List.mem_append.mp hd with h | h
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp h
      exact ⟨d'.val, (A.mem_body d' 0).mp hd', congrArg Subtype.val (Sum.inl.inj hx)⟩
    · obtain ⟨d', _, rfl⟩ := List.mem_map.mp h
      cases hx
  · rintro ⟨d, hd, hx⟩
    have hl : R.tail d ≠ s.vertex := hx ▸ x.property
    refine ⟨.inl ⟨d, hl⟩, List.mem_append_left _ (List.mem_map.mpr ⟨⟨d, hl⟩,
      (A.mem_body ⟨d, hl⟩ 0).mpr hd, rfl⟩), congrArg Sum.inl (Subtype.ext hx)⟩

theorem join_bd_inr (y : t.LiveVertex) :
    (∃ d ∈ (A.joinFaces B).word (.inl 0), (s.sew t portPair).tail d = .inr y) ↔
      ∃ d ∈ B.book.word (.inl 0), T.tail d = y.val := by
  change (∃ d ∈ (A.body 0).map Sum.inl ++ (B.body (facePair 0)).map Sum.inr,
      (s.sew t portPair).tail d = .inr y) ↔ _
  rw [SocketFaces.facePair_zero]
  constructor
  · rintro ⟨d, hd, hy⟩
    rcases List.mem_append.mp hd with h | h
    · obtain ⟨d', _, rfl⟩ := List.mem_map.mp h
      cases hy
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp h
      exact ⟨d'.val, (B.mem_body d' 0).mp hd', congrArg Subtype.val (Sum.inr.inj hy)⟩
  · rintro ⟨d, hd, hy⟩
    have hl : T.tail d ≠ t.vertex := hy ▸ y.property
    refine ⟨.inr ⟨d, hl⟩, List.mem_append_right _ (List.mem_map.mpr ⟨⟨d, hl⟩,
      (B.mem_body ⟨d, hl⟩ 0).mpr hd, rfl⟩), congrArg Sum.inr (Subtype.ext hy)⟩

end JoinBoundary

/-! ### Prism extensions -/

theorem extend_map (A : Piece n m) : A.extend.map = A.socket.sew Prism.socket portPair := rfl

theorem extend_bd (A : Piece n m) (z : A.extend.V) :
    pieceBd A.extend z ↔
      ∃ d ∈ (A.faces.joinFaces Prism.faces).word (.inl 0),
        (A.socket.sew Prism.socket portPair).tail d = z := by
  have hfront := A.extend.faces.front 0
  have ha : A.extend.socket.port 0 ∈ A.extend.faces.book.word (.inl 0) := by
    rcases hw : A.extend.faces.book.word (.inl 0) with _ | ⟨c, l⟩
    · rw [hw] at hfront; cases hfront
    · rw [hw] at hfront
      cases hfront
      exact List.mem_cons_self
  have ha' : A.extend.socket.port 0 ∈ (A.faces.joinFaces Prism.faces).word (.inl 0) :=
    A.faces.join_keeps_right_boundary Prism.faces ⟨Prism.otherSocket.port 0, _⟩
      Prism.other_mem_boundary
  have key := follows_mem_iff (A.extend.faces.book.follows (.inl 0))
    ((A.faces.joinFaces Prism.faces).follows (.inl 0)) ha ha'
  unfold pieceBd
  exact exists_congr fun d => and_congr_left fun _ => key d

theorem extend_inv (A : Piece n m) (hA : PieceClean A) :
    pieceInv A.extend = pieceInv A ∧ PieceClean A.extend := by
  constructor
  · unfold pieceInv
    have e : rinv A.extend.map (pieceBd A.extend) =
        rinv (A.socket.sew Prism.socket portPair)
          (fun z => ∃ d ∈ (A.faces.joinFaces Prism.faces).word (.inl 0),
            (A.socket.sew Prism.socket portPair).tail d = z) := by
      unfold rinv
      simp only [extend_bd]
      rfl
    rw [e, sew_rinv A.socket Prism.socket portPair _ (pieceBd A)
      (fun y => ∃ d ∈ Prism.faces.book.word (.inl 0), Prism.map.tail d = y)
      (join_bd_inl A.faces Prism.faces) (join_bd_inr A.faces Prism.faces) hA (prism_clean _),
      prism_rinv, add_zero]
  · exact sew_clean_inr A.socket Prism.socket portPair hA (prism_clean _) _
      (fun y h => absurd h (by rw [prism_rdeg]; omega))

/-- `k` prism extensions. -/
noncomputable def iterExtend (A : Piece n m) : (k : ℕ) → Piece (n + 2 * k) (m + 2 * k)
  | 0 => A
  | k + 1 => (iterExtend A k).extend

theorem iterExtend_inv (A : Piece n m) (hA : PieceClean A) (k : ℕ) :
    pieceInv (iterExtend A k) = pieceInv A ∧ PieceClean (iterExtend A k) := by
  induction k with
  | zero => exact ⟨rfl, hA⟩
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := extend_inv (iterExtend A k) ih.2
    exact ⟨h₁.trans ih.1, h₂⟩

/-! ### The closing join -/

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

private theorem close_card (A : Piece n m) (B : Piece a b) :
    Fintype.card (Fin 2 ⊕ (A.F ⊕ B.F)) = m + b + 2 := by
  simp only [Fintype.card_sum, Fintype.card_fin, A.count, B.count]
  omega

/-- The face book of the closing join, indexed as a sphere map needs. -/
noncomputable def closeChart (A : Piece n m) (B : Piece a b) :
    Faces (A.socket.sew B.socket portPair) (Unit ⊕ Fin (m + b + 2)) :=
  (A.faces.joinFaces B.faces).reindex
    (((Equiv.refl Unit).sumCongr (Fintype.equivFinOfCardEq (close_card A B)).symm).trans
      (closeIndex A.F B.F))

theorem closeChart_boundary_word (A : Piece n m) (B : Piece a b) :
    (closeChart A B).word (.inl ()) = (A.faces.joinFaces B.faces).word (.inl 0) := rfl

theorem closeChart_boundary (A : Piece n m) (B : Piece a b) :
    ((closeChart A B).word (.inl ())).length = n + a - 2 := by
  rw [closeChart_boundary_word, SocketFaces.join_length_seam, SocketFaces.facePair_zero,
    A.boundary, B.boundary]
  have := A.boundary_min
  have := B.boundary_min
  omega

theorem closeChart_pentagons (A : Piece n m) (B : Piece a b) (f : Fin (m + b + 2)) :
    ((closeChart A B).word (.inr f)).length = 5 := by
  change ((A.faces.joinFaces B.faces).word
    (closeIndex _ _ (.inr ((Fintype.equivFinOfCardEq (close_card A B)).symm f)))).length = _
  generalize (Fintype.equivFinOfCardEq (close_card A B)).symm f = g
  rcases g with i | (i | i)
  · fin_cases i
    · change ((A.faces.joinFaces B.faces).word (.inl 1)).length = _
      rw [SocketFaces.join_length_seam, SocketFaces.facePair_one, A.triangle, B.quad]
    · change ((A.faces.joinFaces B.faces).word (.inl 2)).length = _
      rw [SocketFaces.join_length_seam, SocketFaces.facePair_two, A.quad, B.triangle]
  · exact (SocketFaces.join_length_left _ _ i).trans (A.pentagons i)
  · exact (SocketFaces.join_length_right _ _ i).trans (B.pentagons i)

theorem closeChart_euler (A : Piece n m) (B : Piece a b) :
    2 * Fintype.card (A.socket.LiveVertex ⊕ B.socket.LiveVertex) + 2 * (m + b + 2 + 1) =
      n + a - 2 + 5 * (m + b + 2) + 4 := by
  rw [Fintype.card_sum, A.socket.card_live, B.socket.card_live]
  have h₁ := A.euler
  have h₂ := B.euler
  have h₃ := A.robust.1
  have h₄ := B.robust.1
  have h₅ := A.boundary_min
  have h₆ := B.boundary_min
  omega

/-- The closing join of two pieces, as a counted map. -/
noncomputable def closeMap (A : Piece n m) (B : Piece a b) : PentMap (n + a - 2) (m + b + 2) :=
  ⟨_, (closeChart A B).toSphere (closeChart_boundary A B) (closeChart_pentagons A B)
      (closeChart_euler A B),
    (closeChart A B).toSphere_robust (closeChart_boundary A B) (closeChart_pentagons A B)
      (closeChart_euler A B) (A.socket.sew_robust B.socket portPair A.robust B.robust)⟩

theorem closeMap_invariant (A : Piece n m) (B : Piece a b) (hA : PieceClean A)
    (hB : PieceClean B) : invariant (closeMap A B).map = pieceInv A + pieceInv B := by
  change invariant ((closeChart A B).toSphere _ _ _) = _
  rw [toSphere_invariant, closeChart_boundary_word]
  exact sew_rinv A.socket B.socket portPair _ (pieceBd A) (pieceBd B)
    (join_bd_inl A.faces B.faces) (join_bd_inr A.faces B.faces) hA hB

/-! ### Transport and the two-parity family -/

/-- Transport along equalities of the parameters. -/
def PentMap.cast {n p n' p' : ℕ} (hn : n = n') (hp : p = p') (A : PentMap n p) :
    PentMap n' p' := hn ▸ hp ▸ A

theorem PentMap.invariant_cast {n p n' p' : ℕ} (hn : n = n') (hp : p = p') (A : PentMap n p) :
    invariant (A.cast hn hp).map = invariant A.map := by
  subst hn; subst hp; rfl

/-- `A` extended by prisms and closed by `B₀` or `B₁` according to parity. -/
noncomputable def pairMap {na nb : ℕ} (A : Piece na (na + 5)) (B₀ : Piece nb (nb + 5))
    (B₁ : Piece (nb + 1) (nb + 1 + 5)) (n : ℕ) (hn : na + nb ≤ n + 2) : PentMap n (n + 14) :=
  if h : (n + 2 - (na + nb)) % 2 = 0 then
    (closeMap (iterExtend A ((n + 2 - (na + nb)) / 2)) B₀).cast
      (by have := A.boundary_min; have := B₀.boundary_min; omega)
      (by have := A.boundary_min; have := B₀.boundary_min; omega)
  else
    (closeMap (iterExtend A ((n + 2 - (na + nb)) / 2)) B₁).cast
      (by have := A.boundary_min; have := B₀.boundary_min; omega)
      (by have := A.boundary_min; have := B₀.boundary_min; omega)

theorem pairMap_invariant {na nb : ℕ} (A : Piece na (na + 5)) (B₀ : Piece nb (nb + 5))
    (B₁ : Piece (nb + 1) (nb + 1 + 5)) (n : ℕ) (hn : na + nb ≤ n + 2)
    (cA : PieceClean A) (c₀ : PieceClean B₀) (c₁ : PieceClean B₁)
    (h₁ : pieceInv B₁ = pieceInv B₀) :
    invariant (pairMap A B₀ B₁ n hn).map = pieceInv A + pieceInv B₀ := by
  let I : PentMap n (n + 14) → ℕ × ℕ := fun X => invariant X.map
  change I (pairMap A B₀ B₁ n hn) = _
  unfold pairMap
  split
  · show invariant (PentMap.cast _ _ _).map = _
    rw [PentMap.invariant_cast, closeMap_invariant _ _ (iterExtend_inv A cA _).2 c₀,
      (iterExtend_inv A cA _).1]
  · show invariant (PentMap.cast _ _ _).map = _
    rw [PentMap.invariant_cast, closeMap_invariant _ _ (iterExtend_inv A cA _).2 c₁,
      (iterExtend_inv A cA _).1, h₁]

end Pentagulation.Six
