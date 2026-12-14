import Pentagulation.PentagulationLowerPeelingFan
import Pentagulation.PentagulationLowerCutPath

/-!
# The link meets the old boundary in boundary order

Two consecutive encounters of the pivot link with the outer face are joined by
a link segment whose inner vertices are interior. If the far encounter came
first along the outer face, cutting along the segment would produce a side that
takes a pivot face, so the pivot would be an off-fence vertex of that side;
but the pivot is on the outer face, and a side keeps every dart at its
off-fence vertices, including an outer one.
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical


variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F] [DecidableEq V] [DecidableEq F]
  {K : Disk V D F}

/-- A side that does not take the outer face keeps no boundary vertex off its fence. -/
theorem Fence.Side.not_keepsVertex_of_onBoundary {k : ℕ} {C : K.Fence k} (S : Fence.Side C)
    (hout : ¬ S.takes none) {u : V} (hu : K.OnBoundary u) (hS : S.keepsVertex u)
    (hoff : u ∉ Set.range (K.tail ∘ C.dart)) : False := by
  obtain ⟨d, hd, hf⟩ := hu
  have hk := S.keeps_of_off_fence d (hd ▸ hS) (hd ▸ hoff)
  rcases hk with h | ⟨i, hi⟩
  · rw [hf] at h; exact hout h
  · exact hoff ⟨i, by simp [Function.comp_apply, hi, hd]⟩

omit [DecidableEq V] in
/-- An outer dart has both ends on the outer face. -/
theorem onBoundary_head_of_outer {d : D} (hd : K.face d = none) :
    K.OnBoundary (K.tail (K.reverse d)) :=
  ⟨K.next d, K.facial_step d, (K.face_next d).trans hd⟩

/-- Any predicate on faces that holds on the outer face and passes across every
edge holds on every face. -/
theorem face_closure (P : Option F → Prop) (h0 : P none)
    (hstep : ∀ d, P (K.face d) → P (K.face (K.reverse d))) (f : Option F) : P f := by
  have hc := K.rotationData.face_connected none f
  induction hc with
  | refl => exact h0
  | tail _ hadj ih =>
    obtain ⟨d, hd, hd'⟩ := hadj
    change K.face d = _ at hd
    change K.face (K.reverse d) = _ at hd'
    rw [← hd']
    exact hstep d (hd ▸ ih)

variable (K) in
theorem tail_next_iter_ne_pivot {d₀ : D} (hd : K.face d₀ = none) {c : ℕ} (hc1 : 1 ≤ c)
    (hc : c < K.boundaryLength) : K.tail ((K.next^[c]) d₀) ≠ K.tail d₀ := by
  intro h
  have := K.boundary_tail_inj d₀ hd (a₁ := ⟨c, hc⟩) (a₂ := ⟨0, by omega⟩) h
  simp only [Fin.mk.injEq] at this
  omega


variable {d₀ : D}

theorem face_down (hreg : K.Regular) (hd : K.face d₀ = none) (hk : 2 ≤ K.degree (K.tail d₀))
    {n : ℕ} (hn : n < K.linkLen d₀) :
    ∃ l, 1 ≤ l ∧ l < K.degree (K.tail d₀) ∧ K.face (K.down d₀ n) = K.face (K.spoke d₀ l) := by
  obtain ⟨l, hl1, hlk, -, -, heq⟩ := K.down_spec hreg hd hk n hn
  exact ⟨l, hl1, hlk, by rw [heq, K.face_next_pow]⟩

theorem face_down_ne_none (hreg : K.Regular) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {n : ℕ} (hn : n < K.linkLen d₀) :
    K.face (K.down d₀ n) ≠ none := by
  obtain ⟨l, hl1, hlk, he⟩ := K.face_down hreg hd hk hn
  rw [he]
  exact K.spoke_face_ne_none hd (by omega) hlk

/-- The link segment between two encounters, read back from the later one. -/
def segmentPath (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {i i' c c' : ℕ} (hii : i < i') (hi' : i' ≤ K.linkLen d₀)
    (hcc : c ≤ c')
    (hx : K.dvert d₀ i = K.tail ((K.next^[c]) d₀)) (hy : K.dvert d₀ i' = K.tail ((K.next^[c']) d₀))
    (hbetween : ∀ m, i < m → m < i' → ¬ K.OnBoundary (K.dvert d₀ m))
    (hoff : ∀ n, i ≤ n → n < i' → K.face (K.reverse (K.reverse (K.down d₀ n))) ≠ none ∧
      K.face (K.reverse (K.down d₀ n)) ≠ none) :
    K.InteriorPath (i' - i) ((K.next^[c]) d₀) (c' - c) where
  vertex t := K.dvert d₀ (i' - t)
  dart t := K.reverse (K.down d₀ (i' - 1 - t))
  simple := by
    intro t u h
    have := K.dvert_inj hreg hprop hd hk (by omega) (by omega) h
    exact Fin.ext (by omega)
  tail_eq t := by
    change K.tail (K.reverse (K.down d₀ (i' - 1 - t))) = K.dvert d₀ (i' - t.val)
    rw [K.head_down]
    congr 1
    omega
  head_eq t := by
    change K.tail (K.reverse (K.reverse (K.down d₀ (i' - 1 - t)))) = K.dvert d₀ (i' - (t.val + 1))
    rw [K.reverse_involutive]
    unfold dvert
    congr 2
    omega
  start_vertex := by
    change K.dvert d₀ (i' - 0) = _
    rw [Nat.sub_zero, hy, ← Function.iterate_add_apply, Nat.sub_add_cancel hcc]
  end_vertex := by
    change K.dvert d₀ (i' - (i' - i)) = _
    rw [show i' - (i' - i) = i by omega, hx]
  internal t ht0 ht := hbetween _ (by omega) (by omega)
  off_outer t := by
    have := hoff (i' - 1 - t) (by have := t.isLt; omega) (by omega)
    exact ⟨this.2, this.1⟩

/-- Consecutive encounters of the link with the outer face occur in boundary order. -/
theorem encounter_order (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {i i' c c' : ℕ} (hii : i < i') (hi' : i' ≤ K.linkLen d₀)
    (hc1 : 1 ≤ c) (hc : c < K.boundaryLength) (hc1' : 1 ≤ c') (hc' : c' < K.boundaryLength)
    (hx : K.dvert d₀ i = K.tail ((K.next^[c]) d₀)) (hy : K.dvert d₀ i' = K.tail ((K.next^[c']) d₀))
    (hbetween : ∀ m, i < m → m < i' → ¬ K.OnBoundary (K.dvert d₀ m)) : c' < c := by
  by_contra hle
  have hne : c ≠ c' := by
    intro h
    subst h
    have := K.dvert_inj hreg hprop hd hk (by omega) hi' (hx.trans hy.symm)
    omega
  have hcc : c < c' := by omega
  have hoff : ∀ n, i ≤ n → n < i' → K.face (K.reverse (K.reverse (K.down d₀ n))) ≠ none ∧
      K.face (K.reverse (K.down d₀ n)) ≠ none := by
    intro n hn1 hn2
    refine ⟨by rw [K.reverse_involutive]; exact K.face_down_ne_none hreg hd hk (by omega), ?_⟩
    intro hout
    have h1 : K.OnBoundary (K.dvert d₀ (n + 1)) := ⟨_, K.head_down d₀ n, hout⟩
    have h2 : K.OnBoundary (K.dvert d₀ n) := by
      have := onBoundary_head_of_outer hout
      rwa [K.reverse_involutive] at this
    by_cases hm : i' = i + 1
    · subst hm
      have hn : n = i := by omega
      subst hn
      -- the reversed link edge is the outer dart leaving `w_{c'}`
      have hstart : K.reverse (K.down d₀ n) = (K.next^[c']) d₀ :=
        K.face_simple _ _ (hout.trans ((K.face_iterate d₀ c').trans hd).symm)
          ((K.head_down d₀ n).trans hy)
      have hhead : K.tail ((K.next^[c' + 1]) d₀) = K.tail ((K.next^[c]) d₀) := by
        rw [Function.iterate_succ_apply', K.facial_step, ← hstart, K.reverse_involutive]
        exact hx
      by_cases hb : c' + 1 < K.boundaryLength
      · have := K.boundary_tail_inj d₀ hd (a₁ := ⟨c' + 1, hb⟩) (a₂ := ⟨c, hc⟩) hhead
        simp only [Fin.mk.injEq] at this
        omega
      · have hcb : c' + 1 = K.boundaryLength := by omega
        rw [hcb, K.boundary_period d₀ hd] at hhead
        exact K.tail_next_iter_ne_pivot hd hc1 hc hhead.symm
    · by_cases hn : n = i
      · exact hbetween (n + 1) (by omega) (by omega) h1
      · exact hbetween n (by omega) (by omega) h2
  let P := K.segmentPath hreg hprop hd hk hii hi' hcc.le hx hy hbetween hoff
  have hs : K.face ((K.next^[c]) d₀) = none := (K.face_iterate d₀ c).trans hd
  obtain ⟨C, E, A, B, hout, -, -, -, -, -, hC1, hC2, -, -⟩ :=
    P.exists_disks (by omega) hs (by omega)
  -- the first path dart of the fence is the reverse of a link dart
  let t₀ : Fin (c' - c + (i' - i)) := ⟨c' - c, by omega⟩
  have hdart : C.dart t₀ = K.reverse (K.down d₀ (i' - 1)) := by
    rw [hC2 t₀ le_rfl]
    change K.reverse (K.down d₀ (i' - 1 - (c' - c - (c' - c)))) = _
    rw [Nat.sub_self, Nat.sub_zero]
  have htake := A.takes_backward t₀
  rw [hdart, K.reverse_involutive] at htake
  obtain ⟨l, hl1, hlk, hface⟩ := K.face_down hreg hd hk (n := i' - 1) (by omega)
  rw [hface] at htake
  have hkeep : A.keepsVertex (K.tail d₀) := ⟨K.spoke d₀ l, Or.inl htake, K.tail_spoke d₀ l⟩
  refine A.not_keepsVertex_of_onBoundary hout.1 ⟨d₀, rfl, hd⟩ hkeep ?_
  rintro ⟨t, ht⟩
  change K.tail (C.dart t) = K.tail d₀ at ht
  by_cases htj : t.val < c' - c
  · rw [hC1 t htj, ← Function.iterate_add_apply] at ht
    exact K.tail_next_iter_ne_pivot hd (c := t.val + c) (by omega) (by omega) ht
  · rw [hC2 t (by omega)] at ht
    change K.tail (K.reverse (K.down d₀ (i' - 1 - (t.val - (c' - c))))) = _ at ht
    rw [K.head_down] at ht
    exact K.dvert_ne_pivot hreg hd hk (by omega) ht

end Pentagulation.LowerBridge.Disk
