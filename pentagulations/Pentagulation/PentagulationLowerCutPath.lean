import Pentagulation.PentagulationLowerCutCrosscut
import Pentagulation.PentagulationLowerLeafArc

/-!
# Boundary-to-boundary path cuts

A path meeting the old boundary just at its ends determines two oriented
fences by adjoining the two rim arcs. Their sides are the crosscut disks.
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  {K : Disk V D F}

/-- A simple directed path, including both end vertices. -/
structure DirectedPath (K : Disk V D F) (m : ℕ) where
  vertex : Fin (m + 1) → V
  dart : Fin m → D
  simple : Function.Injective vertex
  tail_eq : ∀ i, K.tail (dart i) = vertex i.castSucc
  head_eq : ∀ i, K.tail (K.reverse (dart i)) = vertex i.succ

namespace DirectedPath

variable {m a b : ℕ} (P : K.DirectedPath m)

def reversed : K.DirectedPath m where
  vertex i := P.vertex i.rev
  dart i := K.reverse (P.dart i.rev)
  simple := P.simple.comp Fin.rev_injective
  tail_eq i := by rw [P.head_eq, Fin.rev_castSucc]
  head_eq i := by rw [K.reverse_involutive, P.tail_eq, Fin.rev_succ]

def UsesEdge (d : D) : Prop := d ∈ Set.range P.dart ∨ K.reverse d ∈ Set.range P.dart

theorem usesEdge_reverse (d : D) : P.UsesEdge (K.reverse d) ↔ P.UsesEdge d := by
  unfold UsesEdge
  rw [K.reverse_involutive d, or_comm]

theorem range_dart_reversed (d : D) :
    d ∈ Set.range P.reversed.dart ↔ K.reverse d ∈ Set.range P.dart := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.rev, (K.reverse_involutive _).symm⟩
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    change K.reverse (P.dart i.rev.rev) = d
    rw [Fin.rev_rev, hi, K.reverse_involutive]

theorem usesEdge_reversed (d : D) : P.reversed.UsesEdge d ↔ P.UsesEdge d := by
  unfold UsesEdge
  rw [P.range_dart_reversed, P.range_dart_reversed, K.reverse_involutive d, or_comm]

private def joinDart (A : K.DirectedPath a) (B : K.DirectedPath b) (i : Fin (a + b)) : D :=
  if h : i.val < a then A.dart ⟨i.val, h⟩ else B.dart ⟨i.val - a, by have := i.isLt; omega⟩

private theorem joinDart_left (A : K.DirectedPath a) (B : K.DirectedPath b)
    (i : Fin (a + b)) (hi : i.val < a) :
    joinDart A B i = A.dart ⟨i.val, hi⟩ := by simp [joinDart, hi]

private theorem joinDart_right (A : K.DirectedPath a) (B : K.DirectedPath b)
    (i : Fin (a + b)) (hi : a ≤ i.val) :
    joinDart A B i = B.dart ⟨i.val - a, by have := i.isLt; omega⟩ := by
  simp [joinDart, Nat.not_lt.mpr hi]

private theorem finRotate_val (i : Fin m) :
    (finRotate m i).val = (i.val + 1) % m := by
  let : NeZero m := ⟨i.pos.ne'⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one']
  simp only [Nat.add_mod_mod]

/-- Join paths with opposite endpoints and otherwise disjoint vertices. -/
def close (A : K.DirectedPath a) (B : K.DirectedPath b) (ha : 0 < a) (hb : 0 < b)
    (hab : A.vertex (Fin.last a) = B.vertex 0) (hba : B.vertex (Fin.last b) = A.vertex 0)
    (hsep : ∀ i : Fin a, ∀ j : Fin b, A.vertex i.castSucc ≠ B.vertex j.castSucc) :
    K.Fence (a + b) where
  dart := joinDart A B
  tail_inj := by
    intro i j h
    change K.tail (joinDart A B i) = K.tail (joinDart A B j) at h
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · rw [joinDart_left _ _ _ hi, joinDart_left _ _ _ hj, A.tail_eq, A.tail_eq] at h
      exact Fin.ext (congrArg (Fin.val : Fin (a + 1) → ℕ) (A.simple h))
    · rw [joinDart_left _ _ _ hi, joinDart_right _ _ _ (Nat.le_of_not_gt hj), A.tail_eq, B.tail_eq] at h
      exact (hsep _ _ h).elim
    · rw [joinDart_right _ _ _ (Nat.le_of_not_gt hi), joinDart_left _ _ _ hj, A.tail_eq, B.tail_eq] at h
      exact (hsep _ _ h.symm).elim
    · rw [joinDart_right _ _ _ (Nat.le_of_not_gt hi), joinDart_right _ _ _ (Nat.le_of_not_gt hj),
        B.tail_eq, B.tail_eq] at h
      have he := congrArg Fin.val (B.simple h)
      change i.val - a = j.val - a at he
      exact Fin.ext (by omega)
  joins i := by
    let j := finRotate (a + b) i
    change K.tail (K.reverse (joinDart A B i)) = K.tail (joinDart A B j)
    have hi := i.isLt
    by_cases h₀ : i.val + 1 < a + b
    · have hj : j.val = i.val + 1 := (finRotate_val i).trans (Nat.mod_eq_of_lt h₀)
      by_cases h₁ : i.val + 1 < a
      · rw [joinDart_left _ _ _ (by omega : i.val < a), joinDart_left _ _ _ (by omega : j.val < a),
          A.head_eq, A.tail_eq]
        exact congrArg A.vertex (Fin.ext hj.symm)
      · by_cases h₂ : i.val < a
        · have h₂' : i.val + 1 = a := by omega
          rw [joinDart_left _ _ _ h₂, joinDart_right _ _ _ (by omega : a ≤ j.val),
            A.head_eq, B.tail_eq]
          exact (congrArg A.vertex (Fin.ext h₂')).trans (hab.trans
            (congrArg B.vertex (Fin.ext (by change 0 = j.val - a; omega))))
        · rw [joinDart_right _ _ _ (by omega : a ≤ i.val), joinDart_right _ _ _ (by omega : a ≤ j.val),
            B.head_eq, B.tail_eq]
          exact congrArg B.vertex (Fin.ext (by change (i.val - a) + 1 = j.val - a; omega))
    · have hw : i.val + 1 = a + b := by omega
      have hj : j.val = 0 := by rw [finRotate_val, hw, Nat.mod_self]
      rw [joinDart_right _ _ _ (by omega : a ≤ i.val), joinDart_left _ _ _ (by omega : j.val < a),
        A.tail_eq, B.head_eq]
      exact (congrArg B.vertex (Fin.ext (by change i.val - a + 1 = b; omega))).trans
        (hba.trans (congrArg A.vertex (Fin.ext hj.symm)))

theorem range_close (A : K.DirectedPath a) (B : K.DirectedPath b) (ha hb hab hba hsep) (d : D) :
    d ∈ Set.range (close A B ha hb hab hba hsep).dart ↔
      d ∈ Set.range A.dart ∨ d ∈ Set.range B.dart := by
  change d ∈ Set.range (joinDart A B) ↔ _
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val < a
    · exact Or.inl ⟨⟨i.val, hi⟩, (joinDart_left A B i hi).symm⟩
    · exact Or.inr ⟨⟨i.val - a, by have := i.isLt; omega⟩,
        (joinDart_right A B i (Nat.le_of_not_gt hi)).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨i.castAdd b, joinDart_left A B _ i.isLt⟩
    · refine ⟨j.natAdd a, (joinDart_right A B _ (by simp)).trans ?_⟩
      exact congrArg B.dart (Fin.ext (by simp))

theorem seam_close (A : K.DirectedPath a) (B : K.DirectedPath b) (ha hb hab hba hsep) (d : D) :
    (close A B ha hb hab hba hsep).OnSeam d ↔ A.UsesEdge d ∨ B.UsesEdge d := by
  unfold Fence.OnSeam UsesEdge
  rw [range_close, range_close]
  tauto

end DirectedPath

variable [DecidableEq F] [DecidableEq V] [DecidableEq D]

private noncomputable def rimSegment (start : D) (hs : K.face start = none)
    (lo len : ℕ) (h₁ : lo + len ≤ K.boundaryLength) (h₂ : len < K.boundaryLength) :
    K.DirectedPath len where
  dart i := (K.next^[lo + i.val]) start
  vertex i := K.tail ((K.next^[lo + i.val]) start)
  tail_eq _ := rfl
  head_eq i := by
    simp only [← K.facial_step, Fin.val_succ, ← Nat.add_assoc,
      Function.iterate_succ_apply' K.next]
  simple := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    have aux (x y : Fin (len + 1)) (hx : lo + x.val < K.boundaryLength)
        (hy : lo + y.val < K.boundaryLength)
        (hxy : K.tail ((K.next^[lo + x.val]) start) = K.tail ((K.next^[lo + y.val]) start)) : x = y := by
      have he := K.boundary_tail_inj start hs
        (a₁ := ⟨lo + x.val, hx⟩) (a₂ := ⟨lo + y.val, hy⟩) hxy
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
    by_cases hi' : lo + i.val < K.boundaryLength <;> by_cases hj' : lo + j.val < K.boundaryLength
    · exact aux i j hi' hj' h
    · have he : lo + j.val = K.boundaryLength := by omega
      change K.tail ((K.next^[lo + i.val]) start) = K.tail ((K.next^[lo + j.val]) start) at h
      rw [he, K.boundary_period start hs] at h
      have hh := K.boundary_tail_inj start hs
        (a₁ := ⟨lo + i.val, hi'⟩) (a₂ := ⟨0, by omega⟩) h
      have hh' : lo + i.val = 0 := congrArg Fin.val hh
      omega
    · have he : lo + i.val = K.boundaryLength := by omega
      change K.tail ((K.next^[lo + i.val]) start) = K.tail ((K.next^[lo + j.val]) start) at h
      rw [he, K.boundary_period start hs] at h
      have hh := K.boundary_tail_inj start hs
        (a₁ := ⟨lo + j.val, hj'⟩) (a₂ := ⟨0, by omega⟩) h.symm
      have hh' : lo + j.val = 0 := congrArg Fin.val hh
      omega
    · exact Fin.ext (by omega)

omit [DecidableEq V] [DecidableEq D] in
private theorem outer_reverse_ne (hb : 3 ≤ K.boundaryLength) (d : D) (hd : K.face d = none) :
    K.face (K.reverse d) ≠ none := by
  intro hr
  have hh : K.next d = K.reverse d :=
    K.face_simple _ _ ((K.face_next d).trans (hd.trans hr.symm)) (K.facial_step d)
  have hreverse : K.next (K.reverse d) = d := K.face_simple _ _
    ((K.face_next _).trans (hr.trans hd.symm)) ((K.facial_step _).trans (congrArg K.tail (K.reverse_involutive d)))
  have he : (K.next ^ 2) d = (K.next ^ 0) d := by
    simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hh, hreverse]
  have hne : (2 : ℕ) = 0 := (K.face_isCycleOn none).injOn_pow_apply ((K.mem_faceDarts ..).mpr hd)
    (by exact hb) (by change 0 < K.boundaryLength; omega) he
  omega

/-- A path from the end of the chosen first outer arc back to its start,
with its internal vertices off the outer face. -/
structure InteriorPath (K : Disk V D F) (m : ℕ) (start : D) (j : ℕ)
    extends K.DirectedPath m where
  start_vertex : vertex 0 = K.tail ((K.next^[j]) start)
  end_vertex : vertex (Fin.last m) = K.tail start
  internal : ∀ (i : Fin (m + 1)), 0 < i.val → i.val < m → ¬ K.OnBoundary (vertex i)
  off_outer : ∀ i, K.face (dart i) ≠ none ∧ K.face (K.reverse (dart i)) ≠ none

namespace InteriorPath

variable {m : ℕ} {start : D} {j : ℕ} (P : K.InteriorPath m start j)

include P

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
private theorem arc_positive (hm : 0 < m) :
    0 < j := by
  by_contra! hz
  have he : j = 0 := Nat.eq_zero_of_le_zero hz
  have ht₀ : K.tail ((K.next^[j]) start) = K.tail start := by rw [he, Function.iterate_zero_apply]
  have ht : P.vertex 0 = P.vertex (Fin.last m) := P.start_vertex.trans (ht₀.trans P.end_vertex.symm)
  have heq := congrArg Fin.val (P.simple ht)
  simp only [Fin.val_zero, Fin.val_last] at heq
  omega

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem span_ge_three (hs : K.face start = none)
    (hm : 0 < m) : j + m ≥ 3 := by
  by_contra! hn
  have hj' := P.arc_positive hm
  have h₁ : j = 1 := by omega
  have h₂ : m = 1 := by omega
  have ht : K.tail (K.reverse (P.dart ⟨0, hm⟩)) = K.tail start := by
    rw [P.head_eq, show (⟨0, hm⟩ : Fin m).succ = Fin.last m from Fin.ext h₂.symm]
    exact P.end_vertex
  have hh : K.tail (P.dart ⟨0, hm⟩) = K.tail (K.next start) := by
    rw [P.tail_eq, show (⟨0, hm⟩ : Fin m).castSucc = 0 from Fin.ext rfl]
    exact P.start_vertex.trans (congrArg K.tail (by simp only [h₁, Function.iterate_one]))
  have hr : K.reverse (P.dart ⟨0, hm⟩) = start :=
    K.unique_dart (Prod.ext ht (by
      change K.tail (K.reverse (K.reverse (P.dart ⟨0, hm⟩))) = K.tail (K.reverse start)
      rw [K.reverse_involutive, ← K.facial_step]
      exact hh))
  exact (P.off_outer ⟨0, hm⟩).2 (hr.symm ▸ hs)

omit [DecidableEq V] [DecidableEq D] in
theorem span_compl_ge_three (hs : K.face start = none) (hj : j < K.boundaryLength)
    (hm : 0 < m) : K.boundaryLength - j + m ≥ 3 := by
  by_contra! hn
  have h₁ : K.boundaryLength - j = 1 := by omega
  have h₂ : m = 1 := by omega
  let e := (K.next^[j]) start
  have he : K.face e = none := (K.face_iterate start j).trans hs
  have hnxt : K.next e = start := by
    change K.next ((K.next^[j]) start) = start
    rw [← Function.iterate_succ_apply' K.next, show j.succ = K.boundaryLength by omega,
      K.boundary_period start hs]
  have ht : K.tail (P.dart ⟨0, hm⟩) = K.tail e := by
    rw [P.tail_eq]
    exact P.start_vertex
  have hh : K.tail (K.reverse (P.dart ⟨0, hm⟩)) = K.tail (K.reverse e) := by
    rw [P.head_eq, ← K.facial_step e, hnxt,
      show (⟨0, hm⟩ : Fin m).succ = Fin.last m from Fin.ext h₂.symm]
    exact P.end_vertex
  have hr : P.dart ⟨0, hm⟩ = e := K.unique_dart (Prod.ext ht hh)
  exact (P.off_outer ⟨0, hm⟩).1 (hr.symm ▸ he)

omit [DecidableEq V] [DecidableEq D] in
private theorem boundary_ge_three (hm : 0 < m) (hs : K.face start = none) :
    3 ≤ K.boundaryLength := by
  by_contra! hb
  have htwo : K.boundaryLength = 2 := by have := K.boundaryLength_ge_two; omega
  have hperiod := K.boundary_period start hs
  rw [htwo] at hperiod
  have hstep : K.next (K.next start) = start := by
    simpa only [Function.iterate_succ_apply' K.next, Function.iterate_zero_apply] using hperiod
  have hr : K.reverse start = K.next start :=
    K.unique_dart (Prod.ext (K.facial_step start).symm (by
      change K.tail (K.reverse (K.reverse start)) = K.tail (K.reverse (K.next start))
      rw [K.reverse_involutive, ← K.facial_step (K.next start), hstep]))
  let i : Fin m := ⟨m - 1, by omega⟩
  have hend : i.succ = Fin.last m := Fin.ext (by simp only [i, Fin.val_succ, Fin.val_last]; omega)
  have ht : K.tail start = K.tail (K.reverse (P.dart i)) := by
    rw [P.head_eq, hend, P.end_vertex]
  obtain ⟨n, hn⟩ := K.vertex_orbit start (K.reverse (P.dart i)) ht
  have hf : (K.next ∘ K.reverse) start = start := by
    simp only [Function.comp_apply, hr, hstep]
  have hi : ((K.next ∘ K.reverse)^[n]) start = start := Function.IsFixedPt.iterate hf n
  exact (P.off_outer i).2 (by rw [hn.symm.trans hi]; exact hs)

omit [DecidableEq V] [DecidableEq D] in
/-- The two cycles obtained from the rim arcs and the interior path. Their
common seam is precisely the path, and each boundary word follows the
corresponding arc and directed path. -/
theorem exists_fences (hm : 0 < m) (hs : K.face start = none) (hj : j < K.boundaryLength) :
    ∃ (C : K.Fence (j + m)) (E : K.Fence (K.boundaryLength - j + m)),
      Fence.Crosscut C E ∧
      (∀ d, (C.OnSeam d ∧ E.OnSeam d) ↔ P.toDirectedPath.UsesEdge d) ∧
      (∀ i, i.val < j → C.dart i = (K.next^[i.val]) start) ∧
      (∀ i (_hi : j ≤ i.val),
        C.dart i = P.dart ⟨i.val - j, by have := i.isLt; omega⟩) ∧
      (∀ i, i.val < K.boundaryLength - j → E.dart i = (K.next^[j + i.val]) start) ∧
      (∀ i (_hi : K.boundaryLength - j ≤ i.val),
        E.dart i = K.reverse (P.dart (⟨i.val - (K.boundaryLength - j),
          by have := i.isLt; omega⟩ : Fin m).rev)) := by
  let b := K.boundaryLength
  have hj₀ := P.arc_positive hm
  have hb : 3 ≤ b := P.boundary_ge_three hm hs
  let A := rimSegment start hs 0 j (by omega) hj
  let B := rimSegment start hs j (b - j) (by omega) (by omega)
  let W := P.toDirectedPath
  let R := W.reversed
  have outerA (d : D) (hd : d ∈ Set.range A.dart) : K.face d = none := by
    obtain ⟨i, rfl⟩ := hd
    exact (K.face_iterate ..).trans hs
  have outerB (d : D) (hd : d ∈ Set.range B.dart) : K.face d = none := by
    obtain ⟨i, rfl⟩ := hd
    exact (K.face_iterate ..).trans hs
  have aw : A.vertex (Fin.last j) = W.vertex 0 := by
    change K.tail ((K.next^[0 + j]) start) = P.vertex 0
    rw [zero_add, P.start_vertex]
  have wa : W.vertex (Fin.last m) = A.vertex 0 := P.end_vertex
  have br : B.vertex (Fin.last (b - j)) = R.vertex 0 := by
    change K.tail ((K.next^[j + (b - j)]) start) = P.vertex (0 : Fin (m + 1)).rev
    rw [Nat.add_sub_of_le (Nat.le_of_lt hj), K.boundary_period start hs, Fin.rev_zero, P.end_vertex]
  have rb : R.vertex (Fin.last m) = B.vertex 0 := by
    change P.vertex (Fin.last m).rev = K.tail ((K.next^[j + 0]) start)
    rw [Fin.rev_last, P.start_vertex, add_zero]
  have rimDist (i : Fin j) (l : Fin (b - j)) : A.vertex i.castSucc ≠ B.vertex l.castSucc := by
    intro h
    change K.tail ((K.next^[0 + i.val]) start) = K.tail ((K.next^[j + l.val]) start) at h
    rw [zero_add] at h
    have he := K.boundary_tail_inj start hs
      (a₁ := ⟨i.val, i.isLt.trans hj⟩) (a₂ := ⟨j + l.val, by have := l.isLt; omega⟩) h
    have hv : i.val = j + l.val := congrArg Fin.val he
    have := i.isLt
    omega
  have asep (i : Fin j) (l : Fin m) : A.vertex i.castSucc ≠ W.vertex l.castSucc := by
    intro h
    by_cases hl : l.val = 0
    · have hlez : l.castSucc = (0 : Fin (m + 1)) := Fin.ext hl
      change K.tail ((K.next^[0 + i.val]) start) = P.vertex l.castSucc at h
      rw [zero_add, hlez, P.start_vertex] at h
      have he := K.boundary_tail_inj start hs
        (a₁ := ⟨i.val, i.isLt.trans hj⟩) (a₂ := ⟨j, hj⟩) h
      exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val he)
    · exact P.internal l.castSucc (Nat.pos_of_ne_zero hl) l.isLt
        ⟨A.dart i, (A.tail_eq i).trans h, outerA _ ⟨i, rfl⟩⟩
  have bsep (i : Fin (b - j)) (l : Fin m) : B.vertex i.castSucc ≠ R.vertex l.castSucc := by
    intro h
    by_cases hl : l.val = 0
    · have hlez : l.castSucc = (0 : Fin (m + 1)) := Fin.ext hl
      change K.tail ((K.next^[j + i.val]) start) = P.vertex l.castSucc.rev at h
      rw [hlez, Fin.rev_zero, P.end_vertex] at h
      have he := K.boundary_tail_inj start hs
        (a₁ := ⟨j + i.val, by have := i.isLt; omega⟩) (a₂ := ⟨0, by omega⟩) h
      have he' : j + i.val = 0 := congrArg Fin.val he
      omega
    · have hrev : l.castSucc.rev.val = m - l.val := by simp [Fin.val_rev]
      exact P.internal l.castSucc.rev (by have := l.isLt; omega) (by omega)
        ⟨B.dart i, (B.tail_eq i).trans h, outerB _ ⟨i, rfl⟩⟩
  let C := DirectedPath.close A W hj₀ hm aw wa asep
  let E := DirectedPath.close B R (by omega) hm br rb bsep
  have hC (d : D) : C.OnSeam d ↔ A.UsesEdge d ∨ W.UsesEdge d :=
    DirectedPath.seam_close A W hj₀ hm aw wa asep d
  have hE (d : D) : E.OnSeam d ↔ B.UsesEdge d ∨ W.UsesEdge d :=
    (DirectedPath.seam_close B R _ hm br rb bsep d).trans (or_congr_right (W.usesEdge_reversed d))
  have cover (d : D) (hd : K.face d = none) : d ∈ Set.range A.dart ∨ d ∈ Set.range B.dart := by
    obtain ⟨i, hi⟩ := (K.boundaryDarts start hs).surjective ⟨d, (K.mem_faceDarts ..).mpr hd⟩
    have he : (K.next^[i.val]) start = d :=
      (K.boundaryDarts_apply start hs i).symm.trans (congrArg Subtype.val hi)
    by_cases hi' : i.val < j
    · refine Or.inl ⟨⟨i.val, hi'⟩, ?_⟩
      change (K.next^[0 + i.val]) start = d
      rwa [zero_add]
    · refine Or.inr ⟨⟨i.val - j, by have := i.isLt; omega⟩, ?_⟩
      change (K.next^[j + (i.val - j)]) start = d
      rw [Nat.add_sub_of_le (Nat.le_of_not_gt hi'), he]
  have disjointArc (d : D) : ¬ (d ∈ Set.range A.dart ∧ d ∈ Set.range B.dart) := by
    rintro ⟨⟨i, hi⟩, ⟨l, hl⟩⟩
    exact rimDist i l ((A.tail_eq i).symm.trans ((congrArg K.tail (hi.trans hl.symm)).trans (B.tail_eq l)))
  have disjointEdges (d : D) : ¬ (A.UsesEdge d ∧ B.UsesEdge d) := by
    rintro ⟨ha | ha, he | he⟩
    · exact disjointArc d ⟨ha, he⟩
    · exact outer_reverse_ne hb d (outerA d ha) (outerB _ he)
    · exact outer_reverse_ne hb d (outerB d he) (outerA _ ha)
    · exact disjointArc _ ⟨ha, he⟩
  have pathOff (d : D) (hd : W.UsesEdge d) : K.face d ≠ none ∧ K.face (K.reverse d) ≠ none := by
    rcases hd with ⟨i, rfl⟩ | ⟨i, hi⟩
    · exact P.off_outer i
    · have he : d = K.reverse (P.dart i) := by rw [hi, K.reverse_involutive]
      rw [he, K.reverse_involutive]
      exact ⟨(P.off_outer i).2, (P.off_outer i).1⟩
  have outerEdges (d : D) : (A.UsesEdge d ∨ B.UsesEdge d) ↔
      (K.face d = none ↔ K.face (K.reverse d) ≠ none) := by
    constructor
    · rintro (h | h)
      · rcases h with h | h
        · exact iff_of_true (outerA d h) (outer_reverse_ne hb d (outerA d h))
        · exact iff_of_false (fun hd => outer_reverse_ne hb d hd (outerA _ h))
            (not_not_intro (outerA _ h))
      · rcases h with h | h
        · exact iff_of_true (outerB d h) (outer_reverse_ne hb d (outerB d h))
        · exact iff_of_false (fun hd => outer_reverse_ne hb d hd (outerB _ h))
            (not_not_intro (outerB _ h))
    · intro h
      by_cases h' : K.face d = none
      · exact (cover d h').imp Or.inl Or.inl
      · have hr : K.face (K.reverse d) = none := Classical.byContradiction fun hn => h' (h.mpr hn)
        exact (cover _ hr).imp Or.inr Or.inr
  have shared (d : D) : (C.OnSeam d ∧ E.OnSeam d) ↔ W.UsesEdge d := by
    rw [hC, hE]
    exact ⟨fun ⟨ha, he⟩ => ha.elim (fun h => he.resolve_left fun h' => disjointEdges d ⟨h, h'⟩) id,
      fun h => ⟨Or.inr h, Or.inr h⟩⟩
  refine ⟨C, E, ⟨?_, ?_, ?_, ?_, ?_⟩, shared, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨0, by omega⟩, ?_⟩
    change K.face (DirectedPath.joinDart A W _) = none
    rw [DirectedPath.joinDart_left _ _ _ (by exact hj₀)]
    exact outerA _ ⟨_, rfl⟩
  · refine ⟨⟨0, by omega⟩, ?_⟩
    change K.face (DirectedPath.joinDart B R _) = none
    rw [DirectedPath.joinDart_left _ _ _ (by change 0 < b - j; omega)]
    exact outerB _ ⟨_, rfl⟩
  · intro d hd
    exact (cover d hd).imp
      (fun h => (DirectedPath.range_close ..).mpr (Or.inl h))
      (fun h => (DirectedPath.range_close ..).mpr (Or.inl h))
  · intro d
    rw [hC, hE, ← outerEdges]
    by_cases hw : W.UsesEdge d
    · have ho : ¬ (A.UsesEdge d ∨ B.UsesEdge d) :=
        fun h => (pathOff d hw).1 ((outerEdges d).mp h |>.mpr (pathOff d hw).2)
      simp [hw, ho]
    · simp only [hw, or_false]
      by_cases ha : A.UsesEdge d
      · have hnB : ¬ B.UsesEdge d := fun h => disjointEdges d ⟨ha, h⟩
        simp [ha, hnB]
      · simp [ha]
  · intro v hv hv'
    obtain ⟨i, hi⟩ := hv
    obtain ⟨l, hl⟩ := hv'
    rcases (DirectedPath.range_close A W hj₀ hm aw wa asep _).mp ⟨i, rfl⟩ with ha | hw
    · rcases (DirectedPath.range_close B R _ hm br rb bsep _).mp ⟨l, rfl⟩ with hB | hR
      · obtain ⟨x, hx⟩ := ha
        obtain ⟨y, hy⟩ := hB
        exfalso
        exact rimDist x y (((A.tail_eq x).symm.trans (congrArg K.tail hx)).trans
          (hi.trans (hl.symm.trans ((congrArg K.tail hy.symm).trans (B.tail_eq y)))))
      · have hW : W.UsesEdge (E.dart l) := (W.usesEdge_reversed _).mp (Or.inl hR)
        exact ⟨_, (shared _).mpr hW |>.1, (shared _).mpr hW |>.2, hl⟩
    · have hW : W.UsesEdge (C.dart i) := Or.inl hw
      exact ⟨_, (shared _).mpr hW |>.1, (shared _).mpr hW |>.2, hi⟩
  · intro i hi
    exact (DirectedPath.joinDart_left A W i hi).trans (by simp [A, rimSegment])
  · intro i hi
    exact DirectedPath.joinDart_right A W i hi
  · intro i hi
    exact DirectedPath.joinDart_left B R i hi
  · intro i hi
    exact DirectedPath.joinDart_right B R i hi

omit [DecidableEq V] [DecidableEq D] in
/-- Cutting along the interior path yields two disks with complementary face
sets and with exactly the path darts and vertices shared. -/
theorem exists_disks (hm : 0 < m) (hs : K.face start = none) (hj : j < K.boundaryLength) :
    ∃ (C : K.Fence (j + m)) (E : K.Fence (K.boundaryLength - j + m))
      (A : Fence.Side C) (B : Fence.Side E),
      (¬ A.takes none ∧ ¬ B.takes none) ∧
      (∀ f : F, A.takes (some f) ↔ ¬ B.takes (some f)) ∧
      (∀ d, A.keeps d ∨ B.keeps d) ∧
      (∀ d, (A.keeps d ∧ B.keeps d) ↔ P.toDirectedPath.UsesEdge d) ∧
      (∀ v, A.keepsVertex v ∨ B.keepsVertex v) ∧
      (∀ v, (A.keepsVertex v ∧ B.keepsVertex v) ↔
        ∃ d, P.toDirectedPath.UsesEdge d ∧ K.tail d = v) ∧
      (∀ i, i.val < j → C.dart i = (K.next^[i.val]) start) ∧
      (∀ i (_hi : j ≤ i.val), C.dart i = P.dart ⟨i.val - j, by have := i.isLt; omega⟩) ∧
      (∀ i, i.val < K.boundaryLength - j → E.dart i = (K.next^[j + i.val]) start) ∧
      (∀ i (_hi : K.boundaryLength - j ≤ i.val),
        E.dart i = K.reverse (P.dart (⟨i.val - (K.boundaryLength - j),
          by have := i.isLt; omega⟩ : Fin m).rev)) := by
  obtain ⟨C, E, hcut, hseam, horder⟩ := P.exists_fences hm hs hj
  obtain ⟨A, B, hout, hf, hd, hshared, hv, hv'⟩ :=
    hcut.exists_sides (P.span_ge_three hs hm) (P.span_compl_ge_three hs hj hm)
  refine ⟨C, E, A, B, hout, hf, hd, fun d => (hshared d).trans (hseam d), hv, (fun v => ?_), horder⟩
  rw [hv' v]
  simp only [← and_assoc, hseam]

end InteriorPath
namespace ChordArc

/-- A chord is a one-edge path between the ends of its chosen rim arc. -/
def interiorPath (A : K.ChordArc) : K.InteriorPath 1 A.start A.span where
  vertex i := if i.val = 0 then K.tail A.chord else K.tail (K.reverse A.chord)
  dart _ := A.chord
  simple := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (K.endpoints_ne A.chord h).elim
    · exact (K.endpoints_ne A.chord h.symm).elim
    · rfl
  tail_eq i := by fin_cases i; rfl
  head_eq i := by fin_cases i; rfl
  start_vertex := A.tail_chord
  end_vertex := A.head_chord
  internal i hi hi' := by omega
  off_outer _ := A.isChord.2.2

end ChordArc
end Pentagulation.LowerBridge.Disk
