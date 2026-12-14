import Pentagulation.PentagulationLowerPeelingOrder

/-!
# Peeling regions

Between consecutive encounters `w_c` (earlier on the link) and `w_{c'}`,
`c' < c`, the link segment runs from `w_c` to `w_{c'}` along pivot-face darts.
Unless it is the single outer edge `w_{c'} w_c`, it is an interior path for the
outer arc from `w_{c'}` to `w_c`, and the side of the cut along it is the
peeling region. Such a side takes no pivot face.
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical


variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F] [DecidableEq V] [DecidableEq F]
  {K : Disk V D F} {d₀ : D}

/-- The link segment between consecutive encounters, as a path for the outer
arc from the later encounter to the earlier one. -/
def regionPath (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {i i' c c' : ℕ} (hii : i < i') (hi' : i' ≤ K.linkLen d₀)
    (hcc : c' ≤ c)
    (hx : K.dvert d₀ i = K.tail ((K.next^[c]) d₀)) (hy : K.dvert d₀ i' = K.tail ((K.next^[c']) d₀))
    (hbetween : ∀ m, i < m → m < i' → ¬ K.OnBoundary (K.dvert d₀ m))
    (hoff : ∀ n, i ≤ n → n < i' → K.face (K.reverse (K.down d₀ n)) ≠ none) :
    K.InteriorPath (i' - i) ((K.next^[c']) d₀) (c - c') where
  vertex t := K.dvert d₀ (i + t)
  dart t := K.down d₀ (i + t)
  simple := by
    intro t u h
    have := K.dvert_inj hreg hprop hd hk (by omega) (by omega) h
    exact Fin.ext (by omega)
  tail_eq t := rfl
  head_eq t := by
    change K.tail (K.reverse (K.down d₀ (i + t))) = K.dvert d₀ (i + (t.val + 1))
    rw [K.head_down, Nat.add_assoc]
  start_vertex := by
    change K.dvert d₀ (i + 0) = _
    rw [Nat.add_zero, hx, ← Function.iterate_add_apply, Nat.sub_add_cancel hcc]
  end_vertex := by
    change K.dvert d₀ (i + (i' - i)) = _
    rw [show i + (i' - i) = i' by omega, hy]
  internal t ht0 ht := hbetween _ (by omega) (by omega)
  off_outer t := ⟨K.face_down_ne_none hreg hd hk (by omega), hoff _ (by omega) (by omega)⟩

/-- The link darts of a segment between consecutive encounters are not outer,
unless the segment is the single outer edge from `w_{c'}` to `w_{c'+1}`. -/
theorem segment_reverse_ne_none (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {i i' c c' : ℕ} (hii : i < i') (hi' : i' ≤ K.linkLen d₀)
    (hc : c < K.boundaryLength) (hc' : c' < K.boundaryLength)
    (hx : K.dvert d₀ i = K.tail ((K.next^[c]) d₀)) (hy : K.dvert d₀ i' = K.tail ((K.next^[c']) d₀))
    (hbetween : ∀ m, i < m → m < i' → ¬ K.OnBoundary (K.dvert d₀ m))
    (hsingle : ¬ (i' = i + 1 ∧ c = c' + 1)) :
    ∀ n, i ≤ n → n < i' → K.face (K.reverse (K.down d₀ n)) ≠ none := by
  intro n hn1 hn2 hout
  have h1 : K.OnBoundary (K.dvert d₀ (n + 1)) := ⟨_, K.head_down d₀ n, hout⟩
  have h2 : K.OnBoundary (K.dvert d₀ n) := by
    have := onBoundary_head_of_outer hout
    rwa [K.reverse_involutive] at this
  by_cases hm : i' = i + 1
  · subst hm
    have hn : n = i := by omega
    subst hn
    have hstart : K.reverse (K.down d₀ n) = (K.next^[c']) d₀ :=
      K.face_simple _ _ (hout.trans ((K.face_iterate d₀ c').trans hd).symm)
        ((K.head_down d₀ n).trans hy)
    have hhead : K.tail ((K.next^[c' + 1]) d₀) = K.tail ((K.next^[c]) d₀) := by
      rw [Function.iterate_succ_apply', K.facial_step, ← hstart, K.reverse_involutive]
      exact hx
    by_cases hb : c' + 1 < K.boundaryLength
    · have := K.boundary_tail_inj d₀ hd (a₁ := ⟨c' + 1, hb⟩) (a₂ := ⟨c, hc⟩) hhead
      simp only [Fin.mk.injEq] at this
      exact hsingle ⟨rfl, this.symm⟩
    · have hcb : c' + 1 = K.boundaryLength := by omega
      rw [hcb, K.boundary_period d₀ hd] at hhead
      have := K.boundary_tail_inj d₀ hd (a₁ := ⟨0, by omega⟩) (a₂ := ⟨c, hc⟩) hhead
      simp only [Fin.mk.injEq] at this
      subst this
      have := K.dvert_ne_pivot hreg hd hk (i := n) (by omega)
      rw [hx] at this
      exact this rfl
  · by_cases hn : n = i
    · exact hbetween (n + 1) (by omega) (by omega) h1
    · exact hbetween n (by omega) (by omega) h2

/-- A side cut along a link segment, on the side of the old arc, takes no pivot face. -/
theorem region_not_takes_spoke {k : ℕ} {C : K.Fence k} (A : Fence.Side C) (hout : ¬ A.takes none)
    (hd : K.face d₀ = none)
    (hoff : K.tail d₀ ∉ Set.range (K.tail ∘ C.dart)) (l : ℕ) :
    ¬ A.takes (K.face (K.spoke d₀ l)) := fun h =>
  A.not_keepsVertex_of_onBoundary hout ⟨d₀, rfl, hd⟩ ⟨K.spoke d₀ l, Or.inl h, K.tail_spoke d₀ l⟩ hoff


/-- The peeling region between consecutive encounters `w_c`, `w_{c'}` (`c' < c`)
that are not joined by their outer edge: a side of the cut along the link
segment, whose fence is the outer arc from `w_{c'}` to `w_c` followed by the
segment, which does not take the outer face, takes no pivot face, and takes the
non-pivot face of every segment dart. -/
theorem exists_region (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {i i' c c' : ℕ} (hii : i < i') (hi' : i' ≤ K.linkLen d₀)
    (hc1' : 1 ≤ c') (hcc : c' < c) (hc : c < K.boundaryLength)
    (hx : K.dvert d₀ i = K.tail ((K.next^[c]) d₀)) (hy : K.dvert d₀ i' = K.tail ((K.next^[c']) d₀))
    (hbetween : ∀ m, i < m → m < i' → ¬ K.OnBoundary (K.dvert d₀ m))
    (hsingle : ¬ (i' = i + 1 ∧ c = c' + 1)) :
    ∃ (C : K.Fence (c - c' + (i' - i))) (A : Fence.Side C),
      ¬ A.takes none ∧
      (∀ t, t.val < c - c' → C.dart t = (K.next^[c' + t.val]) d₀) ∧
      (∀ t, c - c' ≤ t.val → C.dart t = K.down d₀ (i + (t.val - (c - c')))) ∧
      (∀ l, ¬ A.takes (K.face (K.spoke d₀ l))) ∧
      (∀ n, i ≤ n → n < i' → A.takes (K.face (K.reverse (K.down d₀ n)))) := by
  have hoff := K.segment_reverse_ne_none hreg hprop hd hk hii hi' hc (by omega) hx hy hbetween hsingle
  let P := K.regionPath hreg hprop hd hk hii hi' hcc.le hx hy hbetween hoff
  have hs : K.face ((K.next^[c']) d₀) = none := (K.face_iterate d₀ c').trans hd
  obtain ⟨C, E, A, B, hout, -, -, -, -, -, hC1, hC2, -, -⟩ :=
    P.exists_disks (by omega) hs (by omega)
  have hC1' : ∀ t, t.val < c - c' → C.dart t = (K.next^[c' + t.val]) d₀ := by
    intro t ht
    rw [hC1 t ht, ← Function.iterate_add_apply, Nat.add_comm]
  have hC2' : ∀ t, c - c' ≤ t.val → C.dart t = K.down d₀ (i + (t.val - (c - c'))) := by
    intro t ht
    rw [hC2 t ht]
    rfl
  have hvoff : K.tail d₀ ∉ Set.range (K.tail ∘ C.dart) := by
    rintro ⟨t, ht⟩
    change K.tail (C.dart t) = K.tail d₀ at ht
    by_cases htj : t.val < c - c'
    · rw [hC1' t htj] at ht
      exact K.tail_next_iter_ne_pivot hd (c := c' + t.val) (by omega) (by omega) ht
    · rw [hC2' t (by omega)] at ht
      exact K.dvert_ne_pivot hreg hd hk (i := i + (t.val - (c - c'))) (by omega) ht
  refine ⟨C, A, hout.1, hC1', hC2', fun l => region_not_takes_spoke A hout.1 hd hvoff l, ?_⟩
  intro n hn1 hn2
  let t : Fin (c - c' + (i' - i)) := ⟨c - c' + (n - i), by omega⟩
  have h := A.takes_backward t
  rwa [hC2' t (by simp [t]), show i + (t.val - (c - c')) = n by simp [t]; omega] at h


section Disjoint

variable {k k' : ℕ} {C : K.Fence k} {C' : K.Fence k'} (A : Fence.Side C) (A' : Fence.Side C')

private theorem takes_of_reverse_both
    (hdisj : ∀ t t', C.dart t ≠ C'.dart t')
    (hC : ∀ t, ¬ A'.takes (K.face (C.dart t))) (hC' : ∀ t', ¬ A.takes (K.face (C'.dart t')))
    (d : D) (hg : A.takes (K.face (K.reverse d))) (hg' : A'.takes (K.face (K.reverse d))) :
    A.takes (K.face d) := by
  by_cases hs : C.OnSeam d
  · rcases hs with ⟨t, rfl⟩ | ⟨t, ht⟩
    · exfalso
      by_cases hs' : C'.OnSeam (C.dart t)
      · rcases hs' with ⟨t', ht'⟩ | ⟨t', ht'⟩
        · exact hdisj t t' ht'.symm
        · exact hC' t' (by rw [ht']; exact hg)
      · exact hC t ((A'.takes_reverse_iff_of_off _ hs').mp hg')
    · exfalso
      exact hC t (by rw [ht]; exact hg')
  · exact (A.takes_reverse_iff_of_off d hs).mp hg

/-- Two sides whose fences share no dart, and whose fence darts lie on faces the
other side does not take, take disjoint sets of faces. -/
theorem sides_disjoint (hA : ¬ A.takes none) (hA' : ¬ A'.takes none)
    (hdisj : ∀ t t', C.dart t ≠ C'.dart t')
    (hC : ∀ t, ¬ A'.takes (K.face (C.dart t))) (hC' : ∀ t', ¬ A.takes (K.face (C'.dart t')))
    (f : Option F) : ¬ (A.takes f ∧ A'.takes f) := by
  refine face_closure (K := K) (fun f => ¬ (A.takes f ∧ A'.takes f)) (fun h => hA h.1) ?_ f
  intro d hP hboth
  exact hP ⟨takes_of_reverse_both A A' hdisj hC hC' d hboth.1 hboth.2,
    takes_of_reverse_both A' A (fun t' t h => hdisj t t' h.symm) hC' hC d hboth.2 hboth.1⟩

end Disjoint

end Pentagulation.LowerBridge.Disk
