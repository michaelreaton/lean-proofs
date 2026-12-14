import Pentagulation.PentagulationLowerDiskProfile
import Pentagulation.PentagulationLowerLeafArc

/-!
# The fan of a boundary vertex

For an outer dart `d₀` with tail `v`, the darts at `v` are `turn^l d₀`
(`l < deg v`), where `turn d = next (reverse d)`. Only `d₀` is outer; the
bounded faces `face (turn^l d₀)`, `1 ≤ l < deg v`, are the *pivot faces*, and
they are pairwise distinct. The face orbit of `turn^l d₀` returns to `v` through
`reverse (turn^(l-1) d₀)`.
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical


variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F] [DecidableEq V] [DecidableEq F]
  (K : Disk V D F)

/-- The rotation around a vertex. -/
def turn : Equiv.Perm D := K.reverse.trans K.next

theorem turn_apply (d : D) : K.turn d = K.next (K.reverse d) := rfl

theorem tail_turn (d : D) : K.tail (K.turn d) = K.tail d := by
  rw [turn_apply, K.facial_step, K.reverse_involutive]

theorem face_turn (d : D) : K.face (K.turn d) = K.face (K.reverse d) := K.face_next _

theorem tail_turn_pow (d : D) (i : ℕ) : K.tail ((K.turn ^ i) d) = K.tail d := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, tail_turn, ih]

def dartsAt (u : V) : Finset D := Finset.univ.filter fun d => K.tail d = u

@[simp] theorem mem_dartsAt (u : V) (d : D) : d ∈ K.dartsAt u ↔ K.tail d = u := by
  simp [dartsAt]

theorem card_dartsAt (u : V) : (K.dartsAt u).card = K.degree u := rfl

theorem turn_isCycleOn (u : V) : K.turn.IsCycleOn (K.dartsAt u : Set D) := by
  refine ⟨⟨?_, K.turn.injective.injOn, ?_⟩, ?_⟩
  · intro d hd
    simp only [Finset.mem_coe, mem_dartsAt] at hd ⊢
    rw [tail_turn, hd]
  · intro e he
    refine ⟨K.turn.symm e, ?_, K.turn.apply_symm_apply e⟩
    simp only [Finset.mem_coe, mem_dartsAt] at he ⊢
    rw [← he, ← K.tail_turn (K.turn.symm e), K.turn.apply_symm_apply]
  · intro d hd e he
    simp only [Finset.mem_coe, mem_dartsAt] at hd he
    obtain ⟨n, hn⟩ := K.vertex_orbit d e (hd.trans he.symm)
    refine ⟨n, ?_⟩
    simp only [zpow_natCast, Equiv.Perm.coe_pow]
    exact hn

theorem turn_pow_degree (d : D) : (K.turn ^ K.degree (K.tail d)) d = d :=
  (K.turn_isCycleOn (K.tail d)).pow_card_apply ((K.mem_dartsAt _ _).mpr rfl)

theorem turn_pow_injOn (d : D) {i j : ℕ} (hi : i < K.degree (K.tail d)) (hj : j < K.degree (K.tail d))
    (h : (K.turn ^ i) d = (K.turn ^ j) d) : i = j :=
  (K.turn_isCycleOn (K.tail d)).injOn_pow_apply ((K.mem_dartsAt _ _).mpr rfl) hi hj h

theorem exists_turn_pow (d e : D) (h : K.tail e = K.tail d) :
    ∃ i < K.degree (K.tail d), (K.turn ^ i) d = e :=
  (K.turn_isCycleOn (K.tail d)).exists_pow_eq ((K.mem_dartsAt _ _).mpr rfl) ((K.mem_dartsAt _ _).mpr h)

theorem next_pow_size (d : D) : (K.next ^ (K.faceDarts (K.face d)).card) d = d :=
  (K.face_isCycleOn (K.face d)).pow_card_apply ((K.mem_faceDarts _ _).mpr rfl)

theorem next_pow_injOn (d : D) {i j : ℕ} (hi : i < (K.faceDarts (K.face d)).card)
    (hj : j < (K.faceDarts (K.face d)).card) (h : (K.next ^ i) d = (K.next ^ j) d) : i = j :=
  (K.face_isCycleOn (K.face d)).injOn_pow_apply ((K.mem_faceDarts _ _).mpr rfl) hi hj h

theorem face_next_pow (d : D) (i : ℕ) : K.face ((K.next ^ i) d) = K.face d := by
  rw [Equiv.Perm.coe_pow]; exact K.face_iterate d i

/-- Within one face, a vertex occurs at one offset only. -/
theorem next_pow_tail_inj (d : D) {i j : ℕ} (hi : i < (K.faceDarts (K.face d)).card)
    (hj : j < (K.faceDarts (K.face d)).card)
    (h : K.tail ((K.next ^ i) d) = K.tail ((K.next ^ j) d)) : i = j :=
  K.next_pow_injOn d hi hj (K.face_simple _ _ ((K.face_next_pow d i).trans (K.face_next_pow d j).symm) h)

theorem next_pow_pred_size (d : D) (e : D) (he : K.next e = d) :
    (K.next ^ ((K.faceDarts (K.face d)).card - 1)) d = e := by
  have hpos : 0 < (K.faceDarts (K.face d)).card :=
    Finset.card_pos.mpr ⟨d, (K.mem_faceDarts _ _).mpr rfl⟩
  apply K.next.injective
  rw [he, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos, K.next_pow_size]

theorem next_pow_succ (x : D) (a : ℕ) : K.next ((K.next ^ a) x) = (K.next ^ (a + 1)) x := by
  rw [pow_succ', Equiv.Perm.mul_apply]

section Pivot

variable (d₀ : D)

/-- The darts at the tail of `d₀`, in rotation order. -/
def spoke (l : ℕ) : D := (K.turn ^ l) d₀

theorem tail_spoke (l : ℕ) : K.tail (K.spoke d₀ l) = K.tail d₀ := K.tail_turn_pow d₀ l

theorem spoke_succ (l : ℕ) : K.spoke d₀ (l + 1) = K.next (K.reverse (K.spoke d₀ l)) := by
  simp only [spoke, pow_succ', Equiv.Perm.mul_apply, turn_apply]

theorem spoke_degree : K.spoke d₀ (K.degree (K.tail d₀)) = d₀ := K.turn_pow_degree d₀

variable {d₀}

theorem spoke_face_ne_none (hd : K.face d₀ = none) {l : ℕ} (hl0 : 0 < l)
    (hl : l < K.degree (K.tail d₀)) : K.face (K.spoke d₀ l) ≠ none := by
  intro h
  have he : K.spoke d₀ l = K.spoke d₀ 0 :=
    K.face_simple _ _ (h.trans hd.symm) ((K.tail_spoke d₀ l).trans (K.tail_spoke d₀ 0).symm)
  have := K.turn_pow_injOn d₀ hl (by omega) he
  omega

theorem spoke_face_inj {l m : ℕ} (hl : l < K.degree (K.tail d₀)) (hm : m < K.degree (K.tail d₀))
    (h : K.face (K.spoke d₀ l) = K.face (K.spoke d₀ m)) : l = m :=
  K.turn_pow_injOn d₀ hl hm
    (K.face_simple _ _ h ((K.tail_spoke d₀ l).trans (K.tail_spoke d₀ m).symm))

/-- The last outer dart, entering the tail of `d₀`. -/
theorem reverse_prevOuter (hd : K.face d₀ = none) :
    K.reverse ((K.next^[K.boundaryLength - 1]) d₀) = K.spoke d₀ (K.degree (K.tail d₀) - 1) := by
  have hdeg : 0 < K.degree (K.tail d₀) :=
    Finset.card_pos.mpr ⟨d₀, (K.mem_dartsAt _ _).mpr rfl⟩
  have hb := K.boundaryLength_ge_two
  apply K.turn.injective
  rw [turn_apply, K.reverse_involutive, ← Function.iterate_succ_apply' K.next,
    show (K.boundaryLength - 1).succ = K.boundaryLength by omega, K.boundary_period d₀ hd]
  rw [spoke, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hdeg]
  exact (K.turn_pow_degree d₀).symm

/-- The face orbit of a spoke returns to the pivot through the previous spoke. -/
theorem next_pow_spoke_pred (l : ℕ) :
    (K.next ^ ((K.faceDarts (K.face (K.spoke d₀ (l + 1)))).card - 1)) (K.spoke d₀ (l + 1)) =
      K.reverse (K.spoke d₀ l) :=
  next_pow_pred_size K _ _ (K.spoke_succ d₀ l).symm

end Pivot

section Link

variable (d₀ : D)

/-- The length of the `l`-th pivot face. -/
def psize (l : ℕ) : ℕ := (K.faceDarts (K.face (K.spoke d₀ l))).card

/-- The number of link darts in the pivot faces above `l`. -/
def above (l : ℕ) : ℕ := ∑ m ∈ Finset.Ico (l + 1) (K.degree (K.tail d₀)), (K.psize d₀ m - 2)

/-- The number of link darts. -/
def linkLen : ℕ := K.above d₀ 0

/-- Follow the pivot faces downwards: along the face, and past the pivot when the
face returns to it. -/
def linkStep (g : D) : D :=
  if K.tail (K.reverse (K.next g)) = K.tail d₀ then K.turn (K.next g) else K.next g

/-- The `i`-th link dart from the far end of the link. -/
def down (i : ℕ) : D := (K.linkStep d₀)^[i] (K.next (K.spoke d₀ (K.degree (K.tail d₀) - 1)))

theorem above_pred {l : ℕ} (hl : 1 ≤ l) (hlk : l < K.degree (K.tail d₀)) :
    K.above d₀ (l - 1) = K.psize d₀ l - 2 + K.above d₀ l := by
  unfold above
  rw [Nat.sub_add_cancel hl]
  exact Finset.sum_eq_sum_Ico_succ_bot hlk _

theorem above_top : K.above d₀ (K.degree (K.tail d₀) - 1) = 0 := by
  unfold above
  rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]

theorem tail_linkStep (g : D) : K.tail (K.linkStep d₀ g) = K.tail (K.reverse g) := by
  unfold linkStep
  split
  · rw [tail_turn, K.facial_step]
  · rw [K.facial_step]

variable {d₀}

/-- Pivot faces have length at least three. -/
theorem psize_ge (hreg : K.Regular) {l : ℕ} (hl0 : 0 < l) (hl : l < K.degree (K.tail d₀))
    (hd : K.face d₀ = none) : 3 ≤ K.psize d₀ l := by
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp (K.spoke_face_ne_none hd hl0 hl)
  unfold psize
  rw [hf]
  exact hreg.2 f

theorem tail_next_pow_spoke_ne (hd : K.face d₀ = none) {l : ℕ} (hl0 : 0 < l)
    (hl : l < K.degree (K.tail d₀)) {j : ℕ} (hj0 : 0 < j) (hj : j < K.psize d₀ l) :
    K.tail ((K.next ^ j) (K.spoke d₀ l)) ≠ K.tail d₀ := by
  intro h
  have hpos : 0 < K.psize d₀ l := by omega
  have := K.next_pow_tail_inj (K.spoke d₀ l) hj hpos (by
    rw [h, pow_zero, Equiv.Perm.one_apply, K.tail_spoke])
  omega

/-- Each link dart is the `j`-th dart, `1 ≤ j ≤ |f| - 2`, of a pivot face `f`. -/
theorem down_spec (hreg : K.Regular) (hd : K.face d₀ = none) (hk : 2 ≤ K.degree (K.tail d₀)) :
    ∀ i < K.linkLen d₀, ∃ l, 1 ≤ l ∧ l < K.degree (K.tail d₀) ∧ K.above d₀ l ≤ i ∧
      i < K.above d₀ l + (K.psize d₀ l - 2) ∧
      K.down d₀ i = (K.next ^ (i - K.above d₀ l + 1)) (K.spoke d₀ l) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨K.degree (K.tail d₀) - 1, by omega, by omega, by rw [above_top], ?_, ?_⟩
    · have := K.psize_ge hreg (l := K.degree (K.tail d₀) - 1) (by omega) (by omega) hd
      rw [above_top]; omega
    · rw [above_top]
      simp [down]
  | succ i ih =>
    intro hi
    obtain ⟨l, hl1, hlk, hlo, hhi, heq⟩ := ih (by omega)
    have hs := K.psize_ge hreg (l := l) (by omega) hlk hd
    by_cases hin : i + 1 < K.above d₀ l + (K.psize d₀ l - 2)
    · refine ⟨l, hl1, hlk, by omega, hin, ?_⟩
      rw [down, Function.iterate_succ_apply', ← down, heq, linkStep, if_neg]
      · rw [← Equiv.Perm.mul_apply, ← pow_succ']
        congr 2
        omega
      · rw [← K.facial_step, next_pow_succ, next_pow_succ]
        exact K.tail_next_pow_spoke_ne hd (by omega) hlk (by omega) (by omega)
    · have hlast : i + 1 = K.above d₀ l + (K.psize d₀ l - 2) := by omega
      have hl2 : 2 ≤ l := by
        by_contra h
        have hl : l = 1 := by omega
        have h0 : K.above d₀ 0 = K.psize d₀ 1 - 2 + K.above d₀ 1 :=
          K.above_pred d₀ (l := 1) le_rfl (by omega)
        subst hl
        unfold linkLen at hi
        omega
      have hs' := K.psize_ge hreg (l := l - 1) (by omega) (by omega) hd
      have hpred := K.above_pred d₀ (l := l) hl1 hlk
      refine ⟨l - 1, by omega, by omega, by omega, by omega, ?_⟩
      have hoff : i - K.above d₀ l + 1 + 1 = K.psize d₀ l - 1 := by omega
      have hrev : K.next ((K.next ^ (i - K.above d₀ l + 1)) (K.spoke d₀ l)) =
          K.reverse (K.spoke d₀ (l - 1)) := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', hoff]
        have := K.next_pow_spoke_pred (d₀ := d₀) (l - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at this
        exact this
      rw [down, Function.iterate_succ_apply', ← down, heq, linkStep, if_pos, hrev, turn_apply,
        K.reverse_involutive]
      · rw [show i + 1 - K.above d₀ (l - 1) + 1 = 1 by omega, pow_one]
      · rw [hrev, K.reverse_involutive, K.tail_spoke]


theorem face_reverse_spoke (l : ℕ) :
    K.face (K.reverse (K.spoke d₀ l)) = K.face (K.spoke d₀ (l + 1)) := by
  rw [K.spoke_succ, K.face_next]

theorem head_spoke (l : ℕ) :
    K.tail (K.reverse (K.spoke d₀ l)) =
      K.tail ((K.next ^ (K.psize d₀ (l + 1) - 1)) (K.spoke d₀ (l + 1))) := by
  unfold psize
  rw [K.next_pow_spoke_pred]

/-- A vertex other than the pivot on two pivot faces is the head of the spoke
between them. -/
theorem shared_pivot_vertex (hd : K.face d₀ = none) (hprop : K.Proper) {l l' a a' : ℕ}
    (hl0 : 0 < l) (hl : l < K.degree (K.tail d₀)) (hl0' : 0 < l') (hl' : l' < K.degree (K.tail d₀))
    (hne : l ≠ l') (ha : a < K.psize d₀ l) (ha' : a' < K.psize d₀ l')
    (hx : K.tail ((K.next ^ a) (K.spoke d₀ l)) = K.tail ((K.next ^ a') (K.spoke d₀ l')))
    (hv : K.tail ((K.next ^ a) (K.spoke d₀ l)) ≠ K.tail d₀) :
    (l' = l + 1 ∧ a' = K.psize d₀ l' - 1) ∨ (l = l' + 1 ∧ a = K.psize d₀ l - 1) := by
  have hf := K.spoke_face_ne_none hd hl0 hl
  have hf' := K.spoke_face_ne_none hd hl0' hl'
  have hff : K.face (K.spoke d₀ l) ≠ K.face (K.spoke d₀ l') := fun h => hne (K.spoke_face_inj hl hl' h)
  obtain ⟨y, hy, hyr, hor⟩ := hprop (K.spoke d₀ l) (K.spoke d₀ l') hf hf' hff
    ((K.next ^ a) (K.spoke d₀ l)) ((K.next ^ a') (K.spoke d₀ l'))
    (K.face_next_pow _ _) (K.face_next_pow _ _)
    ((K.tail_spoke d₀ l).trans (K.tail_spoke d₀ l').symm) hx
    (fun h => hv (h.symm.trans (K.tail_spoke d₀ l)))
  have hpos : 0 < K.psize d₀ l := by omega
  have hpos' : 0 < K.psize d₀ l' := by omega
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- `y` leaves the pivot inside the face `l`
    obtain ⟨m, hm, rfl⟩ := K.exists_turn_pow d₀ y (h1.trans (K.tail_spoke d₀ l))
    have hml : m = l := K.spoke_face_inj hm hl hy
    subst hml
    have hr := (K.face_reverse_spoke m).symm.trans hyr
    have hm1 : m + 1 < K.degree (K.tail d₀) := by
      by_contra hc
      have : m + 1 = K.degree (K.tail d₀) := by omega
      rw [this, K.spoke_degree] at hr
      exact hf' (hr.symm.trans hd)
    have hl'eq : l' = m + 1 := (K.spoke_face_inj hm1 hl' hr).symm
    subst hl'eq
    left
    refine ⟨rfl, ?_⟩
    have := K.head_spoke (d₀ := d₀) m
    change K.tail (K.reverse (K.spoke d₀ m)) = _ at h2
    rw [this] at h2
    exact (K.next_pow_tail_inj (K.spoke d₀ (m + 1)) (by unfold psize at ha'; exact ha')
      (by unfold psize at hpos'; unfold psize; omega) (hx.symm.trans h2.symm)).trans rfl
  · -- `y` enters the pivot from the face `l`
    obtain ⟨m, hm, hym⟩ := K.exists_turn_pow d₀ (K.reverse y)
      (h2.trans (K.tail_spoke d₀ l))
    change K.spoke d₀ m = K.reverse y at hym
    have hml : m = l' := K.spoke_face_inj hm hl' (by rw [hym]; exact hyr)
    subst hml
    have hr : K.face (K.spoke d₀ (m + 1)) = K.face (K.spoke d₀ l) := by
      rw [← K.face_reverse_spoke, hym, K.reverse_involutive]; exact hy
    have hm1 : m + 1 < K.degree (K.tail d₀) := by
      by_contra hc
      have : m + 1 = K.degree (K.tail d₀) := by omega
      rw [this, K.spoke_degree] at hr
      exact hf (hr.symm.trans hd)
    have hleq : l = m + 1 := (K.spoke_face_inj hm1 hl hr).symm
    subst hleq
    right
    refine ⟨rfl, ?_⟩
    have := K.head_spoke (d₀ := d₀) m
    rw [hym, K.reverse_involutive] at this
    exact K.next_pow_tail_inj (K.spoke d₀ (m + 1)) (by unfold psize at ha; exact ha)
      (by unfold psize at hpos; unfold psize; omega) (h1.symm.trans this)


variable (d₀) in
/-- The link vertices, from the far end of the link. -/
def dvert (i : ℕ) : V := K.tail (K.down d₀ i)

variable (d₀) in
theorem head_down (i : ℕ) : K.tail (K.reverse (K.down d₀ i)) = K.dvert d₀ (i + 1) := by
  unfold dvert down
  rw [Function.iterate_succ_apply', tail_linkStep]

theorem above_anti {l m : ℕ} (h : l ≤ m) : K.above d₀ m ≤ K.above d₀ l := by
  unfold above
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (by omega) le_rfl)

theorem dvert_spec (hreg : K.Regular) (hd : K.face d₀ = none) (hk : 2 ≤ K.degree (K.tail d₀))
    {i : ℕ} (hi : i < K.linkLen d₀) :
    ∃ l a, 1 ≤ l ∧ l < K.degree (K.tail d₀) ∧ 1 ≤ a ∧ a + 2 ≤ K.psize d₀ l ∧
      i + 1 = K.above d₀ l + a ∧ K.dvert d₀ i = K.tail ((K.next ^ a) (K.spoke d₀ l)) := by
  obtain ⟨l, hl1, hlk, hlo, hhi, heq⟩ := K.down_spec hreg hd hk i hi
  exact ⟨l, i - K.above d₀ l + 1, hl1, hlk, by omega, by omega, by omega, by rw [dvert, heq]⟩

theorem linkLen_pos (hreg : K.Regular) (hd : K.face d₀ = none) (hk : 2 ≤ K.degree (K.tail d₀)) :
    1 ≤ K.linkLen d₀ := by
  have h : K.above d₀ 0 = K.psize d₀ 1 - 2 + K.above d₀ 1 :=
    K.above_pred d₀ (l := 1) le_rfl (by omega)
  have hs := K.psize_ge hreg (l := 1) (by omega) (by omega) hd
  unfold linkLen
  omega

/-- The near end of the link is the second boundary vertex. -/
theorem dvert_linkLen (hreg : K.Regular) (hd : K.face d₀ = none) (hk : 2 ≤ K.degree (K.tail d₀)) :
    K.dvert d₀ (K.linkLen d₀) = K.tail ((K.next ^ (K.psize d₀ 1 - 1)) (K.spoke d₀ 1)) := by
  have hM := K.linkLen_pos hreg hd hk
  obtain ⟨l, hl1, hlk, hlo, hhi, heq⟩ := K.down_spec hreg hd hk (K.linkLen d₀ - 1) (by omega)
  have hl : l = 1 := by
    by_contra hne
    have h1 := K.above_pred d₀ (l := l) hl1 hlk
    have h2 : K.above d₀ 0 = K.psize d₀ 1 - 2 + K.above d₀ 1 :=
      K.above_pred d₀ (l := 1) le_rfl (by omega)
    have h3 := K.above_anti (d₀ := d₀) (show 1 ≤ l - 1 by omega)
    have hs := K.psize_ge hreg (l := 1) (by omega) (by omega) hd
    unfold linkLen at hhi
    omega
  subst hl
  have h2 : K.above d₀ 0 = K.psize d₀ 1 - 2 + K.above d₀ 1 :=
    K.above_pred d₀ (l := 1) le_rfl (by omega)
  have hs := K.psize_ge hreg (l := 1) (by omega) (by omega) hd
  have hrw := K.head_down d₀ (K.linkLen d₀ - 1)
  rw [Nat.sub_add_cancel hM] at hrw
  rw [← hrw, heq, ← K.facial_step, next_pow_succ]
  congr 3
  unfold linkLen at *
  omega

theorem dvert_ne_pivot (hreg : K.Regular) (hd : K.face d₀ = none) (hk : 2 ≤ K.degree (K.tail d₀))
    {i : ℕ} (hi : i ≤ K.linkLen d₀) : K.dvert d₀ i ≠ K.tail d₀ := by
  rcases Nat.lt_or_ge i (K.linkLen d₀) with hi | hi
  · obtain ⟨l, a, hl1, hlk, ha1, ha2, -, hv⟩ := K.dvert_spec hreg hd hk hi
    rw [hv]
    exact K.tail_next_pow_spoke_ne hd (by omega) hlk (by omega) (by omega)
  · have hs := K.psize_ge hreg (l := 1) (by omega) (by omega) hd
    rw [show i = K.linkLen d₀ by omega, K.dvert_linkLen hreg hd hk]
    exact K.tail_next_pow_spoke_ne hd (by omega) (by omega) (by omega) (by omega)

/-- The link is a simple path. -/
theorem dvert_inj (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {i j : ℕ} (hi : i ≤ K.linkLen d₀) (hj : j ≤ K.linkLen d₀)
    (h : K.dvert d₀ i = K.dvert d₀ j) : i = j := by
  have key : ∀ {i j : ℕ}, i < K.linkLen d₀ → j ≤ K.linkLen d₀ → K.dvert d₀ i = K.dvert d₀ j → i = j := by
    intro i j hi hj h
    obtain ⟨l, a, hl1, hlk, ha1, ha2, hia, hv⟩ := K.dvert_spec hreg hd hk hi
    have hvne := K.dvert_ne_pivot hreg hd hk hi.le
    rcases Nat.lt_or_ge j (K.linkLen d₀) with hj' | hj'
    · obtain ⟨l', a', hl1', hlk', ha1', ha2', hja, hv'⟩ := K.dvert_spec hreg hd hk hj'
      by_cases hll : l = l'
      · subst hll
        have := K.next_pow_tail_inj (K.spoke d₀ l) (i := a) (by unfold psize at ha2; omega)
          (by unfold psize at ha2'; omega) (hv.symm.trans (h.trans hv'))
        omega
      · rw [hv] at hvne
        rcases K.shared_pivot_vertex hd hprop (by omega) hlk (by omega) hlk' hll (by omega) (by omega)
          (hv.symm.trans (h.trans hv')) hvne with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
    · have hjM : j = K.linkLen d₀ := by omega
      subst hjM
      have hs := K.psize_ge hreg (l := 1) (by omega) (by omega) hd
      have hw := K.dvert_linkLen hreg hd hk
      by_cases hll : l = 1
      · subst hll
        have := K.next_pow_tail_inj (K.spoke d₀ 1) (i := a) (by unfold psize at ha2; omega)
          (by unfold psize at hs; unfold psize; omega) (hv.symm.trans (h.trans hw))
        unfold psize at ha2 this
        omega
      · rw [hv] at hvne
        rcases K.shared_pivot_vertex hd hprop (by omega) hlk (by omega) (by omega) hll (by omega)
          (by omega) (hv.symm.trans (h.trans hw)) hvne with ⟨h1, -⟩ | ⟨-, h2⟩ <;> omega
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact key (by omega) hj h
  · exact hij
  · exact (key (by omega) hi h.symm).symm

end Link

end Pentagulation.LowerBridge.Disk
