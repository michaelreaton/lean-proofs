import Pentagulation.PentagulationLowerCutRegion

/-!
# Cutting a disk between two boundary vertices

The two fences run along the complementary outer arcs and back along the
crosscut in opposite directions. The hypotheses record the resulting incidence
of the two fence walks. This applies to a chord by taking a one-edge crosscut.
-/

namespace Pentagulation.LowerBridge.Disk.Fence

open scoped Classical
open SphereMap (two_eq_zero)

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  {K : Disk V D F} {k l : ℕ} {C : K.Fence k} {E : K.Fence l}

/-- Incidence of the two oriented cycles formed by a proper boundary-to-boundary
cut. Each old outer dart occurs on one of the two cycles. The common seam is the
path, with each of its vertices occurring on both cycles. -/
structure Crosscut (C : K.Fence k) (E : K.Fence l) : Prop where
  left_outer : ∃ i, K.face (C.dart i) = none
  right_outer : ∃ i, K.face (E.dart i) = none
  outer_covered : ∀ d, K.face d = none → d ∈ Set.range C.dart ∨ d ∈ Set.range E.dart
  seam_xor : ∀ d, (C.OnSeam d ↔ ¬ E.OnSeam d) ↔
    (K.face d = none ↔ K.face (K.reverse d) ≠ none)
  common_vertices : ∀ v, v ∈ Set.range (K.tail ∘ C.dart) → v ∈ Set.range (K.tail ∘ E.dart) →
    ∃ d, C.OnSeam d ∧ E.OnSeam d ∧ K.tail d = v

namespace Crosscut

variable (P : Crosscut C E) (A : Side C) (B : Side E)

include P

theorem left_not_takes_outer : ¬ A.takes none := by
  obtain ⟨i, hi⟩ := P.left_outer
  exact hi ▸ A.not_takes_forward i

theorem right_not_takes_outer : ¬ B.takes none := by
  obtain ⟨i, hi⟩ := P.right_outer
  exact hi ▸ B.not_takes_forward i

omit [Fintype V] [Fintype D] [Fintype F] P in
private theorem sum_zero_iff : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide

omit [Fintype V] [Fintype D] [Fintype F] P in
private theorem sum_one_iff : ∀ a b : ZMod 2, a + b = 1 ↔ (a = 1 ↔ b ≠ 1) := by decide

theorem partition_faces (f : F) : A.takes (some f) ↔ ¬ B.takes (some f) := by
  let out (f : Option F) : ZMod 2 := if f = none then 1 else 0
  let gap (f : Option F) := A.value f + B.value f + out f
  have hgrad (d : D) : gap (K.face d) = gap (K.face (K.reverse d)) := by
    apply (sum_zero_iff ..).mp
    have hbit : (if C.OnSeam d then (1 : ZMod 2) else 0) +
        (if E.OnSeam d then (1 : ZMod 2) else 0) = out (K.face d) + out (K.face (K.reverse d)) := by
      have he := P.seam_xor d
      by_cases hC : C.OnSeam d <;> by_cases hE : E.OnSeam d <;>
        by_cases hf : K.face d = none <;> by_cases hr : K.face (K.reverse d) = none <;>
        simp_all [out, two_eq_zero]
    calc
      _ = (A.value (K.face d) + A.value (K.face (K.reverse d))) +
            (B.value (K.face d) + B.value (K.face (K.reverse d))) +
            (out (K.face d) + out (K.face (K.reverse d))) := by
              unfold gap
              ac_rfl
      _ = 0 := by rw [← A.crosses, ← B.crosses, hbit, two_eq_zero]
  have hsame (g : Option F) : gap none = gap g := by
    induction K.rotationData.face_connected none g with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨d, hd, hr⟩ := h
      change K.face d = _ at hd
      change K.face (K.reverse d) = _ at hr
      exact ih.trans (hd ▸ hr ▸ hgrad d)
  have hz : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
  have ha : A.value none = 0 := hz _ (P.left_not_takes_outer A)
  have hb : B.value none = 0 := hz _ (P.right_not_takes_outer B)
  change A.takes (some f) ↔ ¬ B.takes (some f)
  apply (sum_one_iff ..).mp
  simpa [gap, out, ha, hb] using (hsame (some f)).symm

theorem keeps_cover (d : D) : A.keeps d ∨ B.keeps d := by
  cases hd : K.face d with
  | none => exact (P.outer_covered d hd).imp Or.inr Or.inr
  | some f =>
    by_cases ht : A.takes (some f)
    · exact Or.inl (Or.inl (hd.symm ▸ ht))
    · have ht' : B.takes (some f) := by
        by_contra he
        exact ht ((P.partition_faces A B f).mpr he)
      exact Or.inr (Or.inl (hd.symm ▸ ht'))

omit P in
private theorem keeps_seam {m : ℕ} {X : K.Fence m} (S : Side X) {d : D} (h : X.OnSeam d) :
    S.keeps d := by
  rcases h with ⟨i, rfl⟩ | ⟨i, hi⟩
  · exact Or.inr ⟨i, rfl⟩
  · have he : d = K.reverse (X.dart i) := by rw [hi, K.reverse_involutive]
    exact Or.inl (he ▸ S.takes_backward i)

theorem keeps_both (hk : 3 ≤ k) (d : D) : (A.keeps d ∧ B.keeps d) ↔ C.OnSeam d ∧ E.OnSeam d := by
  refine ⟨?_, fun ⟨h, h'⟩ => ⟨keeps_seam A h, keeps_seam B h'⟩⟩
  intro h
  have atLeast (d : D) (hd : A.keeps d ∧ B.keeps d) : C.OnSeam d ∨ E.OnSeam d := by
    rcases hd with ⟨h | h, h' | h'⟩
    · cases he : K.face d with
      | none => exact (P.left_not_takes_outer A (he ▸ h)).elim
      | some f => exact ((P.partition_faces A B f).mp (he ▸ h) (he ▸ h')).elim
    · exact Or.inr (Or.inl h')
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inl h)
  have noOuter (x : D) (hx : A.keeps x ∧ B.keeps x) : K.face x ≠ none := by
    intro hn
    obtain ⟨hl, hr⟩ := hx
    have hl' := hl.resolve_left fun h => P.left_not_takes_outer A (hn ▸ h)
    have hr' := hr.resolve_left fun h => P.right_not_takes_outer B (hn ▸ h)
    have he := (P.seam_xor x).mpr
      (iff_of_true hn (by
        intro he
        have hr'' := A.keeps_reverse x hl
        have hcontra : K.face (K.reverse x) ≠ none := by
          intro hnone
          have hb : K.reverse x ∈ Set.range C.dart :=
            hr''.resolve_left (fun h => P.left_not_takes_outer A (hnone ▸ h))
          obtain ⟨i, hi⟩ := hl'
          obtain ⟨j, hj⟩ := hb
          -- A crosscut fence cannot use both orientations. The length bound
          -- is derived below from the simple disk boundary when using this lemma.
          exact (C.dart_ne_reverse hk i j (hi.trans
            (by rw [hj, K.reverse_involutive]))).elim
        exact hcontra he))
    exact (he.mp (Or.inl hl')) (Or.inl hr')
  have h₁ := noOuter d h
  have h₂ := noOuter (K.reverse d) ⟨A.keeps_reverse d h.1, B.keeps_reverse d h.2⟩
  have hn : ¬ (C.OnSeam d ↔ ¬ E.OnSeam d) := fun hh =>
    h₁ (((P.seam_xor d).mp hh).mpr h₂)
  rcases atLeast d h with hC | hE
  · exact ⟨hC, Classical.byContradiction fun hnE => hn (iff_of_true hC hnE)⟩
  · exact ⟨Classical.byContradiction fun hnC => hn (iff_of_false hnC (not_not_intro hE)), hE⟩

theorem keepsVertex_cover (v : V) : A.keepsVertex v ∨ B.keepsVertex v := by
  obtain ⟨d, rfl⟩ := K.tail_surjective v
  exact (P.keeps_cover A B d).imp (fun h => ⟨d, h, rfl⟩) (fun h => ⟨d, h, rfl⟩)

theorem keepsVertex_both (hk : 3 ≤ k) (v : V) :
    (A.keepsVertex v ∧ B.keepsVertex v) ↔ ∃ d, C.OnSeam d ∧ E.OnSeam d ∧ K.tail d = v := by
  constructor
  · rintro ⟨ha, hb⟩
    have hf : v ∈ Set.range (K.tail ∘ C.dart) := by
      by_contra hn
      obtain ⟨d, hd, rfl⟩ := hb
      have hh := (P.keeps_both A B hk d).mp ⟨A.keeps_of_off_fence d ha hn, hd⟩
      exact hn (C.onSeam_tail_mem hh.1)
    have hg : v ∈ Set.range (K.tail ∘ E.dart) := by
      by_contra hn
      obtain ⟨d, hd, rfl⟩ := ha
      have hh := (P.keeps_both A B hk d).mp ⟨hd, B.keeps_of_off_fence d hb hn⟩
      exact hn (E.onSeam_tail_mem hh.2)
    exact P.common_vertices v hf hg
  · rintro ⟨d, hc, he, rfl⟩
    obtain ⟨h, h'⟩ := (P.keeps_both A B hk d).mpr ⟨hc, he⟩
    exact ⟨⟨d, h, rfl⟩, ⟨d, h', rfl⟩⟩

/-- The crosscut produces two disks. The selected faces partition the old
bounded faces, and the shared darts and vertices are those of the crosscut.
The two outer permutations follow the supplied fence walks. -/
theorem exists_sides (hk : 3 ≤ k) (hl : 3 ≤ l) :
    ∃ (A : Side C) (B : Side E),
      (¬ A.takes none ∧ ¬ B.takes none) ∧
      (∀ f : F, A.takes (some f) ↔ ¬ B.takes (some f)) ∧
      (∀ d, A.keeps d ∨ B.keeps d) ∧
      (∀ d, (A.keeps d ∧ B.keeps d) ↔ C.OnSeam d ∧ E.OnSeam d) ∧
      (∀ v, A.keepsVertex v ∨ B.keepsVertex v) ∧
      (∀ v, (A.keepsVertex v ∧ B.keepsVertex v) ↔
        ∃ d, C.OnSeam d ∧ E.OnSeam d ∧ K.tail d = v) := by
  obtain ⟨A⟩ := C.exists_cut hk
  obtain ⟨B⟩ := E.exists_cut hl
  exact ⟨A, B, ⟨P.left_not_takes_outer A, P.right_not_takes_outer B⟩,
    P.partition_faces A B, P.keeps_cover A B, P.keeps_both A B hk,
    P.keepsVertex_cover A B, P.keepsVertex_both A B hk⟩

end Crosscut
end Pentagulation.LowerBridge.Disk.Fence
