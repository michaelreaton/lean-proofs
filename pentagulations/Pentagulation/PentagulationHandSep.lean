import Pentagulation.PentagulationHandRotSide

/-!
# Separation of spokes by a crosscut

Spokes are ordered by the rim position of their tail and then backwards in
the rotation at that rim vertex. Two spokes whose heads coincide or are
adjacent close up, with a rim arc, to a fence. Spokes strictly between the
two in this order lie on the other side of the fence from spokes strictly
outside, so their heads cannot be joined avoiding the fence. This is the
Jordan step of the disk argument of Kabenyuk, *Minimal pentagulations of
n-gons*, arXiv:2412.09161v1, §3, in the circular-word form.
-/

namespace Pentagulation.Hand.Geo

open LowerBridge LowerBridge.Disk
open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F] {K : Disk V D F}

/-! ### Fences from a list of darts -/

/-- Cyclic successor below `k`. -/
def nxt (k j : ℕ) : ℕ := if j + 1 < k then j + 1 else 0

theorem finRotate_val {k : ℕ} (i : Fin k) : (finRotate k i).val = nxt k i.val := by
  cases k with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    unfold nxt
    by_cases h : i = Fin.last n
    · subst h; simp
    · have : i.val < n := Fin.val_lt_last h
      simp [h, show i.val + 1 < n + 1 by omega]

/-- Cyclic predecessor below `k`. -/
def prv (k j : ℕ) : ℕ := if j = 0 then k - 1 else j - 1

/-- A closed walk of darts with distinct tails. -/
structure FenceData (K : Disk V D F) (k : ℕ) (g : ℕ → D) : Prop where
  three : 3 ≤ k
  inj : ∀ i j, i < k → j < k → K.tail (g i) = K.tail (g j) → i = j
  join : ∀ j, j < k → K.tail (K.reverse (g j)) = K.tail (g (nxt k j))

namespace FenceData

variable {k : ℕ} {g : ℕ → D} (h : FenceData K k g)

def fence : K.Fence k where
  dart i := g i.val
  tail_inj := fun i j hij => Fin.ext (h.inj _ _ i.isLt j.isLt hij)
  joins i := by
    rw [h.join _ i.isLt, finRotate_val]

theorem mem_range_dart (d : D) : d ∈ Set.range h.fence.dart ↔ ∃ j < k, g j = d := by
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩

theorem mem_fenceVerts (v : V) :
    v ∈ Set.range (K.tail ∘ h.fence.dart) ↔ ∃ j < k, K.tail (g j) = v := by
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩

theorem onSeam_iff (d : D) : h.fence.OnSeam d ↔ ∃ j < k, g j = d ∨ g j = K.reverse d := by
  unfold Fence.OnSeam
  rw [h.mem_range_dart, h.mem_range_dart]
  constructor
  · rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩)
    · exact ⟨j, hj, Or.inl e⟩
    · exact ⟨j, hj, Or.inr e⟩
  · rintro ⟨j, hj, e | e⟩
    · exact Or.inl ⟨j, hj, e⟩
    · exact Or.inr ⟨j, hj, e⟩

theorem seam_at {i : ℕ} (hi : i < k) {d : D} (hd : K.tail d = K.tail (g i)) :
    h.fence.OnSeam d ↔ d = g i ∨ ∃ j < k, nxt k j = i ∧ d = K.reverse (g j) := by
  rw [h.onSeam_iff]
  constructor
  · rintro ⟨j, hj, e | e⟩
    · left
      have := h.inj j i hj hi ((congrArg K.tail e).trans hd)
      subst this; exact e.symm
    · right
      have hn : nxt k j < k := by unfold nxt; split_ifs <;> omega
      refine ⟨j, hj, h.inj _ _ hn hi ?_, ?_⟩
      · rw [← h.join j hj, e, K.reverse_involutive]; exact hd
      · rw [e, K.reverse_involutive]
  · rintro (rfl | ⟨j, hj, -, rfl⟩)
    · exact ⟨i, hi, Or.inl rfl⟩
    · exact ⟨j, hj, Or.inr (K.reverse_involutive _).symm⟩

theorem seam_at' {i : ℕ} (hi : i < k) {d : D} (hd : K.tail d = K.tail (g i)) :
    h.fence.OnSeam d ↔ d = g i ∨ d = K.reverse (g (prv k i)) := by
  rw [h.seam_at hi hd]
  have h3 := h.three
  constructor
  · rintro (e | ⟨j, hj, hn, rfl⟩)
    · exact Or.inl e
    · right
      congr 2
      unfold prv; unfold nxt at hn
      split_ifs at hn ⊢ <;> omega
  · rintro (e | e)
    · exact Or.inl e
    · right
      refine ⟨prv k i, by unfold prv; split_ifs <;> omega, ?_, e⟩
      unfold prv nxt; split_ifs <;> omega

include h in
theorem ne_reverse_prv {i : ℕ} (hi : i < k) : g i ≠ K.reverse (g (prv k i)) := by
  have h3 := h.three
  have hp : prv k i < k := by unfold prv; split_ifs <;> omega
  exact h.fence.dart_ne_reverse h.three ⟨i, hi⟩ ⟨prv k i, hp⟩

end FenceData

/-! ### Rim positions and rotation indices -/

/-- The `r`-th outer dart from `a₀`. -/
def rimDart (K : Disk V D F) (a₀ : D) (r : ℕ) : D := (K.next^[r]) a₀

section Rim

variable (a₀ : D) (h₀ : K.face a₀ = none)
include h₀

theorem rimDart_face (r : ℕ) : K.face (rimDart K a₀ r) = none :=
  (K.face_iterate a₀ r).trans h₀

theorem rimDart_onBoundary (r : ℕ) : K.OnBoundary (K.tail (rimDart K a₀ r)) :=
  ⟨_, rfl, rimDart_face a₀ h₀ r⟩

omit h₀ in
theorem rimDart_succ (r : ℕ) : rimDart K a₀ (r + 1) = K.next (rimDart K a₀ r) :=
  Function.iterate_succ_apply' _ _ _

omit h₀ in
theorem rimDart_head (r : ℕ) :
    K.tail (K.reverse (rimDart K a₀ r)) = K.tail (rimDart K a₀ (r + 1)) := by
  rw [rimDart_succ, K.facial_step]

omit h₀ in
theorem rot_reverse_rimDart (r : ℕ) : rot K (K.reverse (rimDart K a₀ r)) = rimDart K a₀ (r + 1) := by
  rw [rimDart_succ]; change K.next (K.reverse (K.reverse _)) = _; rw [K.reverse_involutive]

theorem rimDart_add_period (r : ℕ) : rimDart K a₀ (r + K.boundaryLength) = rimDart K a₀ r := by
  unfold rimDart
  rw [Function.iterate_add_apply, K.boundary_period a₀ h₀]

theorem rim_inj {r r' : ℕ} (hr : r < K.boundaryLength) (hr' : r' < K.boundaryLength)
    (h : K.tail (rimDart K a₀ r) = K.tail (rimDart K a₀ r')) : r = r' :=
  congrArg Fin.val (K.boundary_tail_inj a₀ h₀ (a₁ := ⟨r, hr⟩) (a₂ := ⟨r', hr'⟩) h)

theorem rim_surj {v : V} (hv : K.OnBoundary v) :
    ∃ r < K.boundaryLength, K.tail (rimDart K a₀ r) = v := by
  obtain ⟨i, hi⟩ := K.exists_boundary_index a₀ h₀ hv
  exact ⟨i.val, i.isLt, hi⟩

end Rim

/-- Rim position of the tail of `d`. -/
noncomputable def rpos (K : Disk V D F) (a₀ : D) (d : D) : ℕ :=
  if h : ∃ r, r < K.boundaryLength ∧ K.tail (rimDart K a₀ r) = K.tail d then Nat.find h else 0

/-- Rotation index of `d` at its rim vertex. -/
noncomputable def ridx (K : Disk V D F) (a₀ : D) (d : D) : ℕ :=
  idx K (rimDart K a₀ (rpos K a₀ d)) d

/-- Order key of a dart leaving the rim. -/
noncomputable def key (K : Disk V D F) (a₀ : D) (d : D) : ℕ :=
  rpos K a₀ d * (Fintype.card D + 1) + (Fintype.card D + 1 - ridx K a₀ d)

private theorem lex_lt {M p p' i i' : ℕ} (hi : i < M) (hi' : i' < M) :
    p * M + (M - i) < p' * M + (M - i') ↔ p < p' ∨ (p = p' ∧ i' < i) := by
  constructor
  · intro h
    rcases lt_trichotomy p p' with hp | rfl | hp
    · exact Or.inl hp
    · right; exact ⟨rfl, by omega⟩
    · exfalso
      have : (p' + 1) * M ≤ p * M := Nat.mul_le_mul_right _ hp
      rw [Nat.add_mul] at this
      omega
  · rintro (hp | ⟨rfl, h⟩)
    · have : (p + 1) * M ≤ p' * M := Nat.mul_le_mul_right _ hp
      rw [Nat.add_mul] at this
      omega
    · omega

section Keys

variable (a₀ : D) (h₀ : K.face a₀ = none)
include h₀

theorem rpos_spec {d : D} (hd : K.OnBoundary (K.tail d)) :
    rpos K a₀ d < K.boundaryLength ∧ K.tail (rimDart K a₀ (rpos K a₀ d)) = K.tail d := by
  have he : ∃ r, r < K.boundaryLength ∧ K.tail (rimDart K a₀ r) = K.tail d := by
    obtain ⟨r, hr, e⟩ := rim_surj a₀ h₀ hd; exact ⟨r, hr, e⟩
  unfold rpos; rw [dif_pos he]; exact Nat.find_spec he

theorem rpos_eq {d : D} {r : ℕ} (hr : r < K.boundaryLength)
    (h : K.tail (rimDart K a₀ r) = K.tail d) : rpos K a₀ d = r := by
  have hd : K.OnBoundary (K.tail d) := h ▸ rimDart_onBoundary a₀ h₀ r
  obtain ⟨hlt, he⟩ := rpos_spec a₀ h₀ hd
  exact rim_inj a₀ h₀ hlt hr (he.trans h.symm)

theorem ridx_lt_card {d : D} (hd : K.OnBoundary (K.tail d)) : ridx K a₀ d < Fintype.card D + 1 := by
  have := idx_lt K (rpos_spec a₀ h₀ hd).2.symm
  have := period_le_card K (rimDart K a₀ (rpos K a₀ d))
  unfold ridx; omega

theorem key_lt_iff {d e : D} (hd : K.OnBoundary (K.tail d)) (he : K.OnBoundary (K.tail e)) :
    key K a₀ d < key K a₀ e ↔
      rpos K a₀ d < rpos K a₀ e ∨ (rpos K a₀ d = rpos K a₀ e ∧ ridx K a₀ e < ridx K a₀ d) :=
  lex_lt (ridx_lt_card a₀ h₀ hd) (ridx_lt_card a₀ h₀ he)

theorem key_injective {d e : D} (hd : K.OnBoundary (K.tail d)) (he : K.OnBoundary (K.tail e))
    (h : key K a₀ d = key K a₀ e) : d = e := by
  have h1 := (key_lt_iff a₀ h₀ hd he).not.mp (by omega)
  have h2 := (key_lt_iff a₀ h₀ he hd).not.mp (by omega)
  have hp : rpos K a₀ d = rpos K a₀ e := by omega
  have hi : ridx K a₀ d = ridx K a₀ e := by omega
  have hte : K.tail e = K.tail (rimDart K a₀ (rpos K a₀ d)) := by
    rw [hp]; exact (rpos_spec a₀ h₀ he).2.symm
  apply idx_injective K (rpos_spec a₀ h₀ hd).2.symm hte
  unfold ridx at hi; rw [hi, hp]

end Keys


/-! ### The separation theorem -/

/-- Adjacency of interior vertices. -/
def IAdj (K : Disk V D F) (x y : V) : Prop :=
  ¬ K.OnBoundary x ∧ ¬ K.OnBoundary y ∧ ∃ d, K.tail d = x ∧ K.tail (K.reverse d) = y

/-- A dart from the rim to the interior. -/
def IsSpoke (K : Disk V D F) (d : D) : Prop :=
  K.OnBoundary (K.tail d) ∧ ¬ K.OnBoundary (K.tail (K.reverse d))

section Sep

variable (a₀ : D) (h₀ : K.face a₀ = none)

/-- The darts of the crosscut fence: the rim arc from `p`, then `s'`, then the
interior path `π` of length `ℓ`, then `s` reversed. -/
def crossDarts (K : Disk V D F) (a₀ : D) (p m ℓ : ℕ) (s s' : D) (π : ℕ → D) (j : ℕ) : D :=
  if j < m then rimDart K a₀ (p + j)
  else if j = m then s'
  else if j < m + 1 + ℓ then π (j - m - 1)
  else K.reverse s

/-- Hypotheses on a crosscut. -/
structure CrossHyp (K : Disk V D F) (a₀ : D) (p q ℓ : ℕ) (s s' : D) (π : ℕ → D) : Prop where
  pq : p ≤ q
  qb : q < K.boundaryLength
  sp : IsSpoke K s
  sp' : IsSpoke K s'
  ps : K.tail (rimDart K a₀ p) = K.tail s
  qs : K.tail (rimDart K a₀ q) = K.tail s'
  ℓle : ℓ ≤ 1
  three : 3 ≤ q - p + 2 + ℓ
  zero : ℓ = 0 → K.tail (K.reverse s) = K.tail (K.reverse s')
  one : ℓ = 1 → K.tail (π 0) = K.tail (K.reverse s') ∧ K.tail (K.reverse (π 0)) = K.tail (K.reverse s)

variable {a₀} {p q ℓ : ℕ} {s s' : D} {π : ℕ → D}

theorem CrossHyp.tail_mid (H : CrossHyp K a₀ p q ℓ s s' π) {j : ℕ} (hm : q - p < j)
    (_hk : j < q - p + 2 + ℓ) :
    K.tail (crossDarts K a₀ p (q - p) ℓ s s' π j) = K.tail (K.reverse s) ∨
      K.tail (crossDarts K a₀ p (q - p) ℓ s s' π j) = K.tail (K.reverse s') := by
  have := H.ℓle
  unfold crossDarts
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs with h
  · right
    have hℓ : ℓ = 1 := by omega
    have := (H.one hℓ).1
    rwa [show j - (q - p) - 1 = 0 by omega]
  · left; rfl

theorem CrossHyp.tail_rim (H : CrossHyp K a₀ p q ℓ s s' π) {j : ℕ} (hm : j ≤ q - p) :
    K.tail (crossDarts K a₀ p (q - p) ℓ s s' π j) = K.tail (rimDart K a₀ (p + j)) := by
  unfold crossDarts
  split_ifs with h1 h2
  · rfl
  · subst h2; rw [show p + (q - p) = q by have := H.pq; omega]; exact H.qs.symm
  · omega
  · omega

theorem CrossHyp.fenceData (H : CrossHyp K a₀ p q ℓ s s' π) (h₀ : K.face a₀ = none) :
    FenceData K (q - p + 2 + ℓ) (crossDarts K a₀ p (q - p) ℓ s s' π) where
  three := H.three
  inj := by
    intro i j hi hj he
    have := H.ℓle
    have := H.pq
    have hy := H.sp.2
    have hy' := H.sp'.2
    rcases Nat.lt_or_ge (q - p) i with hi' | hi' <;> rcases Nat.lt_or_ge (q - p) j with hj' | hj'
    · -- both on the interior part
      rcases H.tail_mid hi' hi with h1 | h1 <;> rcases H.tail_mid hj' hj with h2 | h2
      all_goals
        by_contra hne
        have hℓ : ℓ = 1 := by omega
        obtain ⟨e1, e2⟩ := H.one hℓ
        -- the two interior ends of the path differ
        have hdiff : K.tail (K.reverse s) ≠ K.tail (K.reverse s') := by
          intro h
          exact K.endpoints_ne (π 0) (e1.trans (h.symm.trans e2.symm))
        -- indices m+1 and m+2 carry the two different ends
        have hi2 : i = q - p + 1 ∨ i = q - p + 2 := by omega
        have hj2 : j = q - p + 1 ∨ j = q - p + 2 := by omega
        have tail1 : K.tail (crossDarts K a₀ p (q - p) ℓ s s' π (q - p + 1)) =
            K.tail (K.reverse s') := by
          unfold crossDarts; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          rw [show q - p + 1 - (q - p) - 1 = 0 by omega]; exact e1
        have tail2 : K.tail (crossDarts K a₀ p (q - p) ℓ s s' π (q - p + 2)) =
            K.tail (K.reverse s) := by
          unfold crossDarts; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
        · exact hne rfl
        · exact hdiff (tail2.symm.trans (he.symm.trans tail1))
        · exact hdiff (tail2.symm.trans (he.trans tail1))
        · exact hne rfl
    · exfalso
      rw [H.tail_rim hj'] at he
      rcases H.tail_mid hi' hi with h1 | h1
      · exact H.sp.2 (h1 ▸ he ▸ rimDart_onBoundary a₀ h₀ _)
      · exact H.sp'.2 (h1 ▸ he ▸ rimDart_onBoundary a₀ h₀ _)
    · exfalso
      rw [H.tail_rim hi'] at he
      rcases H.tail_mid hj' hj with h1 | h1
      · exact H.sp.2 (h1 ▸ he.symm ▸ rimDart_onBoundary a₀ h₀ _)
      · exact H.sp'.2 (h1 ▸ he.symm ▸ rimDart_onBoundary a₀ h₀ _)
    · rw [H.tail_rim hi', H.tail_rim hj'] at he
      have := rim_inj a₀ h₀ (by have := H.qb; omega) (by have := H.qb; omega) he
      omega
  join := by
    intro j hj
    have hpq := H.pq
    have := H.ℓle
    unfold nxt
    rcases Nat.lt_or_ge j (q - p) with h1 | h1
    · -- a rim dart
      have hd : crossDarts K a₀ p (q - p) ℓ s s' π j = rimDart K a₀ (p + j) := by
        unfold crossDarts; rw [if_pos h1]
      rw [hd, rimDart_head, if_pos (by omega), H.tail_rim (by omega : j + 1 ≤ q - p)]
      rfl
    · rcases Nat.lt_or_ge (q - p) j with h2 | h2
      · rcases Nat.lt_or_ge (j + 1) (q - p + 2 + ℓ) with h3 | h3
        · -- the first of two interior darts: `j = m + 1`, `ℓ = 1`
          have hℓ : ℓ = 1 := by omega
          have hj : j = q - p + 1 := by omega
          subst hj
          obtain ⟨e1, e2⟩ := H.one hℓ
          rw [if_pos h3]
          unfold crossDarts
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega),
            show q - p + 1 - (q - p) - 1 = 0 by omega]
          exact e2
        · -- the last dart `reverse s` returns to the start
          rw [if_neg (by omega)]
          have hd : crossDarts K a₀ p (q - p) ℓ s s' π j = K.reverse s := by
            unfold crossDarts; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [hd, K.reverse_involutive, H.tail_rim (Nat.zero_le _), Nat.add_zero]
          exact H.ps.symm
      · -- the dart `s'`
        have hj : j = q - p := by omega
        subst hj
        have hd : crossDarts K a₀ p (q - p) ℓ s s' π (q - p) = s' := by
          unfold crossDarts; rw [if_neg (by omega), if_pos rfl]
        rw [hd, if_pos (by have := H.three; omega)]
        unfold crossDarts
        rw [if_neg (by omega), if_neg (by omega)]
        split_ifs with h4
        · have hℓ : ℓ = 1 := by omega
          rw [show q - p + 1 - (q - p) - 1 = 0 by omega]
          exact (H.one hℓ).1.symm
        · have hℓ : ℓ = 0 := by omega
          exact (H.zero hℓ).symm

end Sep

section SepMain

variable {a₀ : D} {p q ℓ : ℕ} {s s' : D} {π : ℕ → D}

theorem CrossHyp.fence_vert_of_interior (H : CrossHyp K a₀ p q ℓ s s' π)
    (h₀ : K.face a₀ = none) {v : V} (hv : ¬ K.OnBoundary v)
    (hy : v ≠ K.tail (K.reverse s)) (hy' : v ≠ K.tail (K.reverse s')) :
    v ∉ Set.range (K.tail ∘ (H.fenceData h₀).fence.dart) := by
  rw [FenceData.mem_fenceVerts]
  rintro ⟨j, hj, he⟩
  rcases Nat.lt_or_ge (q - p) j with h1 | h1
  · rcases H.tail_mid h1 hj with e | e
    · exact hy (he.symm.trans e)
    · exact hy' (he.symm.trans e)
  · rw [H.tail_rim h1] at he
    exact hv (he ▸ rimDart_onBoundary a₀ h₀ _)

theorem CrossHyp.fence_vert_of_rim (H : CrossHyp K a₀ p q ℓ s s' π)
    (h₀ : K.face a₀ = none) {r : ℕ} (hr : r < K.boundaryLength) (hrpq : r < p ∨ q < r) :
    K.tail (rimDart K a₀ r) ∉ Set.range (K.tail ∘ (H.fenceData h₀).fence.dart) := by
  rw [FenceData.mem_fenceVerts]
  rintro ⟨j, hj, he⟩
  have hpq := H.pq
  have hqb := H.qb
  rcases Nat.lt_or_ge (q - p) j with h1 | h1
  · rcases H.tail_mid h1 hj with e | e
    · exact H.sp.2 (e ▸ he ▸ rimDart_onBoundary a₀ h₀ r)
    · exact H.sp'.2 (e ▸ he ▸ rimDart_onBoundary a₀ h₀ r)
  · rw [H.tail_rim h1] at he
    have := rim_inj a₀ h₀ (by omega) hr he
    omega

theorem CrossHyp.not_seam (H : CrossHyp K a₀ p q ℓ s s' π) (h₀ : K.face a₀ = none)
    {t : D} (ht : IsSpoke K t) (hy : K.tail (K.reverse t) ≠ K.tail (K.reverse s))
    (hy' : K.tail (K.reverse t) ≠ K.tail (K.reverse s')) :
    ¬ (H.fenceData h₀).fence.OnSeam t := by
  rw [FenceData.onSeam_iff]
  rintro ⟨j, hj, e | e⟩
  · rcases Nat.lt_or_ge (q - p) j with h1 | h1
    · rcases H.tail_mid h1 hj with e' | e'
      · exact H.sp.2 (e' ▸ e ▸ ht.1)
      · exact H.sp'.2 (e' ▸ e ▸ ht.1)
    · by_cases hm : j = q - p
      · subst hm
        have hd : crossDarts K a₀ p (q - p) ℓ s s' π (q - p) = s' := by
          unfold crossDarts; rw [if_neg (by omega), if_pos rfl]
        rw [hd] at e
        exact hy' (by rw [e])
      · have hd : crossDarts K a₀ p (q - p) ℓ s s' π j = rimDart K a₀ (p + j) := by
          unfold crossDarts; rw [if_pos (by omega)]
        rw [hd] at e
        apply ht.2
        rw [← e, rimDart_head]
        exact rimDart_onBoundary a₀ h₀ _
  · rcases Nat.lt_or_ge (q - p) j with h1 | h1
    · rcases H.tail_mid h1 hj with e' | e'
      · exact hy (e ▸ e')
      · exact hy' (e ▸ e')
    · have := H.tail_rim h1
      rw [e] at this
      exact ht.2 (this ▸ rimDart_onBoundary a₀ h₀ _)

/-- The potential at a spoke at a rim vertex of the fence. -/
theorem CrossHyp.value_at_rim (H : CrossHyp K a₀ p q ℓ s s' π) (h₀ : K.face a₀ = none)
    (S : Fence.Side (H.fenceData h₀).fence) {r : ℕ} (hpr : p ≤ r) (hrq : r ≤ q) {t : D}
    (ht : K.tail t = K.tail (rimDart K a₀ r)) :
    S.value (K.face t) = S.value none +
      ((if idx K (rimDart K a₀ r) (crossDarts K a₀ p (q - p) ℓ s s' π (r - p)) <
          idx K (rimDart K a₀ r) t then 1 else 0) +
       (if idx K (rimDart K a₀ r)
          (K.reverse (crossDarts K a₀ p (q - p) ℓ s s' π (prv (q - p + 2 + ℓ) (r - p)))) <
          idx K (rimDart K a₀ r) t then 1 else 0)) := by
  have hF := H.fenceData h₀
  have hj0 : r - p < q - p + 2 + ℓ := by omega
  have hta : K.tail (crossDarts K a₀ p (q - p) ℓ s s' π (r - p)) = K.tail (rimDart K a₀ r) := by
    rw [H.tail_rim (by omega), show p + (r - p) = r by omega]
  have hp : prv (q - p + 2 + ℓ) (r - p) < q - p + 2 + ℓ := by unfold prv; split_ifs <;> omega
  have hy : K.tail (K.reverse (crossDarts K a₀ p (q - p) ℓ s s' π (prv (q - p + 2 + ℓ) (r - p)))) =
      K.tail (rimDart K a₀ r) := by
    have := (H.fenceData h₀).join _ hp
    rw [this, ← hta]
    congr 2
    unfold nxt prv; split_ifs <;> omega
  rw [← rimDart_face a₀ h₀ r]
  exact value_at S _ _ _ _ ((H.fenceData h₀).ne_reverse_prv hj0) hta hy ht
    (fun d hd => (H.fenceData h₀).seam_at' hj0 (hd.trans hta.symm))

theorem value_reverse_of_not_seam {k : ℕ} {C : K.Fence k} (S : Fence.Side C) {d : D}
    (hn : ¬ C.OnSeam d) : S.value (K.face (K.reverse d)) = S.value (K.face d) := by
  have h := S.crosses d
  rw [if_neg hn] at h
  exact (by decide : ∀ a b : ZMod 2, 0 = a + b → b = a) _ _ h

/-- The potential at a spoke at a rim vertex of the fence, in terms of rotation indices. -/
theorem CrossHyp.value_spoke (H : CrossHyp K a₀ p q ℓ s s' π) (h₀ : K.face a₀ = none)
    (S : Fence.Side (H.fenceData h₀).fence) (hp : rpos K a₀ s = p) (hq : rpos K a₀ s' = q)
    {t : D} (ht : IsSpoke K t) (hpr : p ≤ rpos K a₀ t) (hrq : rpos K a₀ t ≤ q) :
    S.value (K.face t) = S.value none +
      ((if rpos K a₀ t < q then 1 else if ridx K a₀ s' < ridx K a₀ t then 1 else 0) +
       (if p < rpos K a₀ t then 0 else if ridx K a₀ s < ridx K a₀ t then 1 else 0)) := by
  obtain ⟨hrb, hrt⟩ := rpos_spec a₀ h₀ ht.1
  set r := rpos K a₀ t with hr
  have hv := H.value_at_rim h₀ S hpr hrq hrt.symm
  have hl := H.ℓle
  have hk3 := H.three
  have hidx : idx K (rimDart K a₀ r) t = ridx K a₀ t := rfl
  -- the first seam dart
  have hA : (if idx K (rimDart K a₀ r) (crossDarts K a₀ p (q - p) ℓ s s' π (r - p)) <
      idx K (rimDart K a₀ r) t then (1 : ZMod 2) else 0) =
      (if r < q then 1 else if ridx K a₀ s' < ridx K a₀ t then 1 else 0) := by
    by_cases hrq' : r < q
    · have hg : crossDarts K a₀ p (q - p) ℓ s s' π (r - p) = rimDart K a₀ r := by
        unfold crossDarts; rw [if_pos (by omega), show p + (r - p) = r by omega]
      rw [hg, idx_self, if_pos hrq']
      have hne : t ≠ rimDart K a₀ r := by
        intro e
        apply ht.2
        rw [e, rimDart_head]; exact rimDart_onBoundary a₀ h₀ _
      have h0 : idx K (rimDart K a₀ r) t ≠ 0 := by
        intro e
        exact hne (idx_injective K hrt.symm rfl (e.trans (idx_self K _).symm))
      rw [if_pos (by omega)]
    · have hrq'' : r = q := by omega
      have hg : crossDarts K a₀ p (q - p) ℓ s s' π (r - p) = s' := by
        unfold crossDarts; rw [if_neg (by omega), if_pos (by omega)]
      rw [hg, if_neg hrq']
      have : idx K (rimDart K a₀ r) s' = ridx K a₀ s' := by
        unfold ridx; rw [hq, hrq'']
      rw [this, hidx]
  -- the second seam dart
  have hB : (if idx K (rimDart K a₀ r)
      (K.reverse (crossDarts K a₀ p (q - p) ℓ s s' π (prv (q - p + 2 + ℓ) (r - p)))) <
      idx K (rimDart K a₀ r) t then (1 : ZMod 2) else 0) =
      (if p < r then 0 else if ridx K a₀ s < ridx K a₀ t then 1 else 0) := by
    by_cases hpr' : p < r
    · have hpv : prv (q - p + 2 + ℓ) (r - p) = r - p - 1 := by
        unfold prv; rw [if_neg (by omega)]
      have hg : crossDarts K a₀ p (q - p) ℓ s s' π (r - p - 1) = rimDart K a₀ (r - 1) := by
        unfold crossDarts; rw [if_pos (by omega), show p + (r - p - 1) = r - 1 by omega]
      rw [hpv, hg, if_pos hpr']
      have hrot : rot K (K.reverse (rimDart K a₀ (r - 1))) = rimDart K a₀ r := by
        rw [rot_reverse_rimDart, show r - 1 + 1 = r by omega]
      have := idx_le_of_rot_eq K hrot hrt.symm
      rw [if_neg (by omega)]
    · have hrp : r = p := by omega
      have hpv : prv (q - p + 2 + ℓ) (r - p) = q - p + 2 + ℓ - 1 := by
        unfold prv; rw [if_pos (by omega)]
      have hg : crossDarts K a₀ p (q - p) ℓ s s' π (q - p + 2 + ℓ - 1) = K.reverse s := by
        unfold crossDarts; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hpv, hg, K.reverse_involutive, if_neg hpr']
      have : idx K (rimDart K a₀ r) s = ridx K a₀ s := by
        unfold ridx; rw [hp, hrp]
      rw [this, hidx]
  rw [hv, hA, hB]

/-- A crosscut exists for two ordered spokes whose heads coincide or are adjacent. -/
theorem exists_crossHyp (h₀ : K.face a₀ = none) {s s' : D} (hs : IsSpoke K s)
    (hs' : IsSpoke K s') (hkey : key K a₀ s < key K a₀ s')
    (hP : K.tail (K.reverse s) = K.tail (K.reverse s') ∨
      IAdj K (K.tail (K.reverse s)) (K.tail (K.reverse s'))) :
    ∃ ℓ π, CrossHyp K a₀ (rpos K a₀ s) (rpos K a₀ s') ℓ s s' π := by
  obtain ⟨hpb, hps⟩ := rpos_spec a₀ h₀ hs.1
  obtain ⟨hqb, hqs⟩ := rpos_spec a₀ h₀ hs'.1
  have hk := (key_lt_iff a₀ h₀ hs.1 hs'.1).mp hkey
  have hpq : rpos K a₀ s ≤ rpos K a₀ s' := by omega
  by_cases hyy : K.tail (K.reverse s) = K.tail (K.reverse s')
  · refine ⟨0, fun _ => s, hpq, hqb, hs, hs', hps, hqs, by omega, ?_, fun _ => hyy,
      fun h => absurd h (by omega)⟩
    by_contra hlt
    have he : rpos K a₀ s = rpos K a₀ s' := by omega
    have hd : s = s' := K.unique_dart (Prod.ext (hps.symm.trans (he ▸ hqs)) hyy)
    subst hd
    exact lt_irrefl _ hkey
  · obtain ⟨-, -, e, he, he'⟩ := hP.resolve_left hyy
    refine ⟨1, fun _ => K.reverse e, hpq, hqb, hs, hs', hps, hqs, le_rfl, by omega,
      fun h => absurd h (by omega), fun _ => ⟨he', ?_⟩⟩
    rw [K.reverse_involutive]; exact he

/-- **Separation of spokes.** Let `s`, `s'` be spokes, `key s < key s'`, whose heads
coincide or are adjacent. A spoke strictly between them and a spoke strictly
outside them have heads that no interior walk avoiding the two heads joins. -/
theorem sep_geo (h₀ : K.face a₀ = none) {s s' t t' : D} (hs : IsSpoke K s)
    (hs' : IsSpoke K s') (ht : IsSpoke K t) (ht' : IsSpoke K t')
    (hkey : key K a₀ s < key K a₀ s')
    (hin : key K a₀ s < key K a₀ t ∧ key K a₀ t < key K a₀ s')
    (hout : key K a₀ t' < key K a₀ s ∨ key K a₀ s' < key K a₀ t')
    (hP : K.tail (K.reverse s) = K.tail (K.reverse s') ∨
      IAdj K (K.tail (K.reverse s)) (K.tail (K.reverse s')))
    (ht1 : K.tail (K.reverse t) ≠ K.tail (K.reverse s))
    (ht2 : K.tail (K.reverse t) ≠ K.tail (K.reverse s'))
    (ht'1 : K.tail (K.reverse t') ≠ K.tail (K.reverse s))
    (ht'2 : K.tail (K.reverse t') ≠ K.tail (K.reverse s')) :
    ¬ Relation.ReflTransGen
      (fun x z => x ≠ K.tail (K.reverse s) ∧ x ≠ K.tail (K.reverse s') ∧
        z ≠ K.tail (K.reverse s) ∧ z ≠ K.tail (K.reverse s') ∧ IAdj K x z)
      (K.tail (K.reverse t)) (K.tail (K.reverse t')) := by
  intro hwalk
  obtain ⟨ℓ, π, H⟩ := exists_crossHyp h₀ hs hs' hkey hP
  obtain ⟨S⟩ := Fence.exists_cut (H.fenceData h₀).fence H.three
  have hk := (key_lt_iff a₀ h₀ hs.1 hs'.1).mp hkey
  have hi1 := (key_lt_iff a₀ h₀ hs.1 ht.1).mp hin.1
  have hi2 := (key_lt_iff a₀ h₀ ht.1 hs'.1).mp hin.2
  -- the inner spoke has potential one more than the outer face
  have hinner : S.value (K.face t) = S.value none + 1 := by
    rw [H.value_spoke h₀ S rfl rfl ht (by omega) (by omega)]
    congr 1
    split_ifs <;> first | rfl | omega
  have houter : S.value (K.face t') = S.value none := by
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    obtain ⟨hrb', hrt'⟩ := rpos_spec a₀ h₀ ht'.1
    by_cases hmid : rpos K a₀ s ≤ rpos K a₀ t' ∧ rpos K a₀ t' ≤ rpos K a₀ s'
    · rw [H.value_spoke h₀ S rfl rfl ht' hmid.1 hmid.2]
      rcases hout with ho | ho
      · have := (key_lt_iff a₀ h₀ ht'.1 hs.1).mp ho
        split_ifs <;> first | omega | (rw [h2, add_zero])
      · have := (key_lt_iff a₀ h₀ hs'.1 ht'.1).mp ho
        split_ifs <;> first | omega | simp
    · have hoff := H.fence_vert_of_rim h₀ hrb' (r := rpos K a₀ t') (by omega)
      rw [value_eq_of_off S hrt'.symm (hrt' ▸ hoff), rimDart_face a₀ h₀]
  have hwalk' : Relation.ReflTransGen
      (fun u w => u ∉ Set.range (K.tail ∘ (H.fenceData h₀).fence.dart) ∧
        w ∉ Set.range (K.tail ∘ (H.fenceData h₀).fence.dart) ∧
        ∃ d, K.tail d = u ∧ K.tail (K.reverse d) = w)
      (K.tail (K.reverse t)) (K.tail (K.reverse t')) := by
    refine Relation.ReflTransGen.mono ?_ _ _ hwalk
    rintro u w ⟨hu1, hu2, hw1, hw2, hu, hw, hd⟩
    exact ⟨H.fence_vert_of_interior h₀ hu hu1 hu2, H.fence_vert_of_interior h₀ hw hw1 hw2, hd⟩
  have heq := value_walk S hwalk' (H.fence_vert_of_interior h₀ ht.2 ht1 ht2) rfl rfl
  rw [value_reverse_of_not_seam S (H.not_seam h₀ ht ht1 ht2),
    value_reverse_of_not_seam S (H.not_seam h₀ ht' ht'1 ht'2), hinner, houter] at heq
  exact (by decide : ∀ a : ZMod 2, a + 1 ≠ a) _ heq

end SepMain

end Pentagulation.Hand.Geo
