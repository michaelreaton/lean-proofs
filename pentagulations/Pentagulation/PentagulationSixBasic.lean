import Pentagulation.PentagulationSixStatement

/-!
# Map isomorphisms: basic facts and an invariant

* `Isomorphic` is an equivalence relation, and `ExactlySix n` says exactly
  that the quotient by it has six elements (`exactlySix_iff_card`).
* A map isomorphism induces a bijection of vertices and an isomorphism of the
  underlying graphs, so the strong form implies the plain one.
* When `n > 5` a map isomorphism carries the vertices of the marked `n`-gon
  onto the vertices of the marked `n`-gon, and it preserves degrees.
* Hence `invariant`, which counts the vertices of degree four on the marked
  face and the vertices of degree four that neither lie on it nor have a
  neighbour on it, is a map-isomorphism invariant for `n > 5`.
-/

namespace Pentagulation.Six

open Function

variable {n p v w u : ℕ}

theorem rotation_apply (M : SphereMap n p v) (d : Dart n p) :
    rotation M d = faceNext n p (M.reverse d) := rfl

theorem tail_rotation (M : SphereMap n p v) (d : Dart n p) :
    M.tail (rotation M d) = M.tail d := by
  rw [rotation_apply, M.facial_step, M.reverse_involutive d]

theorem tail_rotation_symm (M : SphereMap n p v) (d : Dart n p) :
    M.tail ((rotation M).symm d) = M.tail d := by
  conv_rhs => rw [← (rotation M).apply_symm_apply d]
  rw [tail_rotation]

theorem faceNext_eq (M : SphereMap n p v) (d : Dart n p) :
    faceNext n p d = rotation M (M.reverse d) := by
  rw [rotation_apply, M.reverse_involutive d]

theorem tail_iterate_rotation (M : SphereMap n p v) (d : Dart n p) (k : ℕ) :
    M.tail (((rotation M))^[k] d) = M.tail d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', tail_rotation, ih]

theorem exists_iterate_of_tail_eq (M : SphereMap n p v) {d e : Dart n p}
    (h : M.tail d = M.tail e) : ∃ k, ((rotation M))^[k] d = e :=
  M.vertex_orbit d e h

namespace MapIso

variable {M : SphereMap n p v} {N : SphereMap n p w} {L : SphereMap n p u}

/-- The identity isomorphism. -/
def refl (M : SphereMap n p v) : MapIso M M :=
  ⟨Equiv.refl _, fun _ => rfl, Or.inl fun _ => rfl⟩

/-- The inverse isomorphism. -/
def symm (φ : MapIso M N) : MapIso N M where
  dart := φ.dart.symm
  reverse_comm d := by
    apply φ.dart.injective
    rw [Equiv.apply_symm_apply, φ.reverse_comm, Equiv.apply_symm_apply]
  rotation_comm := by
    rcases φ.rotation_comm with h | h
    · refine Or.inl fun d => φ.dart.injective ?_
      rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]
    · refine Or.inr fun d => φ.dart.injective ?_
      rw [Equiv.apply_symm_apply]
      have := h ((rotation M).symm (φ.dart.symm d))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact (Equiv.eq_symm_apply _).mp this

/-- The composite isomorphism. -/
def trans (φ : MapIso M N) (ψ : MapIso N L) : MapIso M L where
  dart := φ.dart.trans ψ.dart
  reverse_comm d := by simp only [Equiv.trans_apply, φ.reverse_comm, ψ.reverse_comm]
  rotation_comm := by
    have hsymm (d : Dart n p) (h : ∀ d, ψ.dart (rotation N d) = (rotation L).symm (ψ.dart d)) :
        ψ.dart ((rotation N).symm d) = rotation L (ψ.dart d) := by
      apply (rotation L).symm.injective
      rw [← h, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    have hsymm' (d : Dart n p) (h : ∀ d, ψ.dart (rotation N d) = rotation L (ψ.dart d)) :
        ψ.dart ((rotation N).symm d) = (rotation L).symm (ψ.dart d) := by
      apply (rotation L).injective
      rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rcases φ.rotation_comm with h | h <;> rcases ψ.rotation_comm with g | g
    · exact Or.inl fun d => by simp only [Equiv.trans_apply, h, g]
    · exact Or.inr fun d => by simp only [Equiv.trans_apply, h, g]
    · exact Or.inr fun d => by simp only [Equiv.trans_apply, h, hsymm' _ g]
    · exact Or.inl fun d => by simp only [Equiv.trans_apply, h, hsymm _ g]

@[simp] theorem symm_dart (φ : MapIso M N) : φ.symm.dart = φ.dart.symm := rfl

/-- Darts with a common tail go to darts with a common tail. -/
theorem tail_congr (φ : MapIso M N) {d e : Dart n p} (h : M.tail d = M.tail e) :
    N.tail (φ.dart d) = N.tail (φ.dart e) := by
  obtain ⟨k, rfl⟩ := exists_iterate_of_tail_eq M h
  have aux (k : ℕ) : N.tail (φ.dart (((rotation M))^[k] d)) = N.tail (φ.dart d) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', ← ih]
      rcases φ.rotation_comm with g | g
      · rw [g, tail_rotation]
      · rw [g, tail_rotation_symm]
  exact (aux k).symm

/-- The induced map of vertices. -/
noncomputable def vmap (φ : MapIso M N) (x : Fin v) : Fin w :=
  N.tail (φ.dart (M.tail_surjective x).choose)

theorem vmap_tail (φ : MapIso M N) (d : Dart n p) : φ.vmap (M.tail d) = N.tail (φ.dart d) :=
  φ.tail_congr (M.tail_surjective (M.tail d)).choose_spec

/-- The induced bijection of vertices. -/
noncomputable def vertexEquiv (φ : MapIso M N) : Fin v ≃ Fin w where
  toFun := φ.vmap
  invFun := φ.symm.vmap
  left_inv x := by
    obtain ⟨d, rfl⟩ := M.tail_surjective x
    rw [vmap_tail, vmap_tail, symm_dart, Equiv.symm_apply_apply]
  right_inv x := by
    obtain ⟨d, rfl⟩ := N.tail_surjective x
    rw [vmap_tail, vmap_tail, symm_dart, Equiv.apply_symm_apply]

@[simp] theorem vertexEquiv_apply (φ : MapIso M N) (x : Fin v) : φ.vertexEquiv x = φ.vmap x := rfl

/-- The induced isomorphism of the underlying graphs. -/
noncomputable def graphIso (φ : MapIso M N) : M.graph ≃g N.graph where
  toEquiv := φ.vertexEquiv
  map_rel_iff' := by
    intro x y
    change (∃ d, N.tail d = φ.vmap x ∧ N.tail (N.reverse d) = φ.vmap y) ↔
      ∃ d, M.tail d = x ∧ M.tail (M.reverse d) = y
    constructor
    · rintro ⟨d, hx, hy⟩
      refine ⟨φ.dart.symm d, ?_, ?_⟩
      · apply φ.vertexEquiv.injective
        simp only [vertexEquiv_apply, vmap_tail, Equiv.apply_symm_apply, hx]
      · apply φ.vertexEquiv.injective
        simp only [vertexEquiv_apply, vmap_tail, φ.reverse_comm, Equiv.apply_symm_apply, hy]
    · rintro ⟨d, rfl, rfl⟩
      exact ⟨φ.dart d, (φ.vmap_tail d).symm, by rw [vmap_tail, φ.reverse_comm]⟩

/-- Degrees are preserved. -/
theorem card_fiber (φ : MapIso M N) (x : Fin v) :
    (Finset.univ.filter fun d => N.tail d = φ.vmap x).card =
      (Finset.univ.filter fun d => M.tail d = x).card := by
  apply Finset.card_bij' (fun d _ => φ.dart.symm d) (fun d _ => φ.dart d)
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    apply φ.vertexEquiv.injective
    simp only [vertexEquiv_apply, vmap_tail, Equiv.apply_symm_apply, hd]
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [← vmap_tail, hd]
  · intro d _; exact Equiv.apply_symm_apply _ _
  · intro d _; exact Equiv.symm_apply_apply _ _

end MapIso

/-! ### The marked face -/

theorem faceNext_inl (i : Fin n) : faceNext n p (.inl i) = .inl (finRotate n i) := rfl

theorem faceNext_inr (f : Fin p) (j : Fin 5) :
    faceNext n p (.inr (f, j)) = .inr (f, finRotate 5 j) := rfl

theorem finRotate_iterate_val (i : Fin n) (k : ℕ) :
    ((finRotate n)^[k] i).val = (i.val + k) % n := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    induction k with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ k ih =>
      rw [iterate_succ_apply', finRotate_apply, Fin.val_add, ih, Fin.val_one', Nat.add_mod_mod,
        Nat.mod_add_mod, Nat.add_assoc]

theorem faceNext_iterate_inl (i : Fin n) (k : ℕ) :
    ((faceNext n p)^[k] (.inl i)) = .inl ((finRotate n)^[k] i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih, iterate_succ_apply']; rfl

theorem faceNext_iterate_five (f : Fin p) (j : Fin 5) :
    ((faceNext n p)^[5] (.inr (f, j))) = .inr (f, j) := by
  simp only [iterate_succ_apply', iterate_zero_apply, faceNext_inr]
  congr 2
  revert j
  decide

theorem faceNext_symm_iterate_five (f : Fin p) (j : Fin 5) :
    (((faceNext n p).symm)^[5] (.inr (f, j))) = .inr (f, j) := by
  have h := faceNext_iterate_five (n := n) f j
  conv_lhs => rw [← h]
  simp only [iterate_succ_apply', iterate_zero_apply, Equiv.symm_apply_apply]

/-- An injective dart map that turns faces forward or backward keeps the
marked face when it has more than five sides. -/
theorem keeps_inl (g : Dart n p → Dart n p) (hg : Injective g) (σ : Dart n p → Dart n p)
    (hσ : ∀ f j, σ^[5] (.inr (f, j)) = .inr (f, j))
    (comm : ∀ d, g (faceNext n p d) = σ (g d)) (hn : 5 < n) (i : Fin n) :
    ∃ j, g (.inl i) = .inl j := by
  have hit (k : ℕ) (d : Dart n p) : g ((faceNext n p)^[k] d) = σ^[k] (g d) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', comm, ih, iterate_succ_apply']
  rcases hgi : g (.inl i) with j | ⟨f, j⟩
  · exact ⟨j, rfl⟩
  · exfalso
    have h5 := hit 5 (.inl i)
    rw [hgi, hσ, ← hgi] at h5
    have := congrArg (fun d => match d with | .inl a => a.val | .inr _ => n) (hg h5)
    simp only [faceNext_iterate_inl, finRotate_iterate_val] at this
    have hi := i.isLt
    by_cases hlt : i.val + 5 < n
    · rw [Nat.mod_eq_of_lt hlt] at this; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega

/-- The vertices of the marked face. -/
def OnBoundary (M : SphereMap n p v) (x : Fin v) : Prop := ∃ i, M.tail (.inl i) = x

namespace MapIso

variable {M : SphereMap n p v} {N : SphereMap n p w}

theorem onBoundary (φ : MapIso M N) (hn : 5 < n) {x : Fin v} (hx : OnBoundary M x) :
    OnBoundary N (φ.vmap x) := by
  obtain ⟨i, rfl⟩ := hx
  rw [vmap_tail]
  rcases φ.rotation_comm with h | h
  · obtain ⟨j, hj⟩ := keeps_inl φ.dart φ.dart.injective (faceNext n p) faceNext_iterate_five
      (fun d => by rw [faceNext_eq M, h, φ.reverse_comm, ← faceNext_eq N]) hn i
    exact ⟨j, by rw [hj]⟩
  · have comm (d : Dart n p) : N.reverse (φ.dart (faceNext n p d)) =
        (faceNext n p).symm (N.reverse (φ.dart d)) := by
      rw [faceNext_eq M, h, φ.reverse_comm, Equiv.eq_symm_apply, faceNext_eq N,
        N.reverse_involutive, Equiv.apply_symm_apply]
    obtain ⟨j, hj⟩ := keeps_inl (fun d => N.reverse (φ.dart d))
      (N.reverse_involutive.injective.comp φ.dart.injective) _ faceNext_symm_iterate_five comm hn i
    refine ⟨finRotate n j, ?_⟩
    rw [← faceNext_inl (p := p), N.facial_step, ← hj, N.reverse_involutive]

theorem onBoundary_iff (φ : MapIso M N) (hn : 5 < n) (x : Fin v) :
    OnBoundary N (φ.vmap x) ↔ OnBoundary M x := by
  refine ⟨fun h => ?_, φ.onBoundary hn⟩
  have h' := φ.symm.onBoundary hn h
  have e : φ.symm.vmap (φ.vmap x) = x := φ.vertexEquiv.left_inv x
  rwa [e] at h'

end MapIso

/-! ### The invariant -/

/-- The degree of a vertex. -/
def degree (M : SphereMap n p v) (x : Fin v) : ℕ :=
  (Finset.univ.filter fun d => M.tail d = x).card

open Classical in
/-- Vertices of degree four on the marked face, and vertices of degree four
that neither lie on it nor have a neighbour on it. -/
noncomputable def invariant (M : SphereMap n p v) : ℕ × ℕ :=
  ((Finset.univ.filter fun x => degree M x = 4 ∧ OnBoundary M x).card,
   (Finset.univ.filter fun x => degree M x = 4 ∧ ¬ OnBoundary M x ∧
      ∀ y, M.graph.Adj x y → ¬ OnBoundary M y).card)

theorem MapIso.invariant_eq {M : SphereMap n p v} {N : SphereMap n p w} (φ : MapIso M N)
    (hn : 5 < n) : invariant M = invariant N := by
  classical
  have hdeg (x : Fin v) : degree N (φ.vmap x) = degree M x := φ.card_fiber x
  have hadj (x y : Fin v) : N.graph.Adj (φ.vmap x) (φ.vmap y) ↔ M.graph.Adj x y :=
    φ.graphIso.map_rel_iff
  have key {P : Fin v → Prop} {Q : Fin w → Prop} [DecidablePred P] [DecidablePred Q]
      (h : ∀ x, Q (φ.vmap x) ↔ P x) :
      (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (φ.vertexEquiv.subtypeEquiv fun x => (h x).symm)
  unfold invariant
  congr 1
  · refine key ?_
    intro x
    rw [hdeg, φ.onBoundary_iff hn]
  · refine key ?_
    intro x
    rw [hdeg, φ.onBoundary_iff hn]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h y hy => ?_, fun h y hy => ?_⟩)
    · rw [← φ.onBoundary_iff hn]; exact h _ ((hadj x y).mpr hy)
    · obtain ⟨y, rfl⟩ := φ.vertexEquiv.surjective y
      rw [vertexEquiv_apply, φ.onBoundary_iff hn]
      exact h y ((hadj x y).mp hy)

theorem Isomorphic.invariant_eq {A B : PentMap n p} (h : Isomorphic A B) (hn : 5 < n) :
    invariant A.map = invariant B.map :=
  h.elim fun φ => φ.invariant_eq hn

/-! ### The equivalence relation and the quotient -/

theorem Isomorphic.refl (A : PentMap n p) : Isomorphic A A := ⟨MapIso.refl _⟩

theorem Isomorphic.symm {A B : PentMap n p} (h : Isomorphic A B) : Isomorphic B A :=
  h.elim fun φ => ⟨φ.symm⟩

theorem Isomorphic.trans {A B C : PentMap n p} (h : Isomorphic A B) (g : Isomorphic B C) :
    Isomorphic A C :=
  h.elim fun φ => g.elim fun ψ => ⟨φ.trans ψ⟩

theorem Isomorphic.graph {A B : PentMap n p} (h : Isomorphic A B) : GraphIsomorphic A B :=
  h.elim fun φ => ⟨φ.graphIso⟩

/-- Isomorphism classes of counted maps. -/
def isoSetoid (n p : ℕ) : Setoid (PentMap n p) where
  r := Isomorphic
  iseqv := ⟨Isomorphic.refl, Isomorphic.symm, Isomorphic.trans⟩

/-- `ExactlySix n` says that there are exactly six isomorphism classes. -/
theorem exactlySix_iff_card (n : ℕ) :
    ExactlySix n ↔ Nat.card (Quotient (isoSetoid n (n + 14))) = 6 := by
  constructor
  · rintro ⟨rep, hdist, hcov⟩
    have hb : Bijective fun i => (Quotient.mk (isoSetoid n (n + 14)) (rep i)) := by
      refine ⟨fun i j h => hdist i j (Quotient.exact h), ?_⟩
      intro q
      induction q using Quotient.inductionOn with
      | h A =>
        obtain ⟨i, hi⟩ := hcov A
        exact ⟨i, Quotient.sound hi.symm⟩
    rw [← Nat.card_eq_of_bijective _ hb, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro h
    have : Finite (Quotient (isoSetoid n (n + 14))) := Nat.finite_of_card_ne_zero (by omega)
    let e := (Finite.equivFin (Quotient (isoSetoid n (n + 14)))).trans (finCongr h)
    refine ⟨fun i => (e.symm i).out, fun i j hij => ?_, fun A => ?_⟩
    · apply e.symm.injective
      rw [← Quotient.out_eq (e.symm i), ← Quotient.out_eq (e.symm j)]
      exact Quotient.sound hij
    · refine ⟨e (Quotient.mk _ A), ?_⟩
      show Isomorphic A (e.symm (e (Quotient.mk _ A))).out
      rw [Equiv.symm_apply_apply]
      exact Quotient.exact (s := isoSetoid n (n + 14)) (Quotient.out_eq (Quotient.mk _ A)).symm

/-- The strong form implies the plain form. -/
theorem ExactlySixGraphs.exactlySix {n : ℕ} (h : ExactlySixGraphs n) : ExactlySix n := by
  obtain ⟨rep, hdist, hcov⟩ := h
  exact ⟨rep, fun i j hij => hdist i j hij.graph, hcov⟩

end Pentagulation.Six
