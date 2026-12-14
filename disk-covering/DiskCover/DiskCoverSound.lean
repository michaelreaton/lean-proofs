import DiskCover.DiskCoverCheck

/-!
# Soundness of the disjoint unit disk certificate checkers

Scaled coordinates: a real centre `c` is represented by `(R c₀ + 2^27, R c₁ + 2^27)` with
`R = 65536000`.  A `Config` is an assignment of such centres to the 42 points with every point
within distance `R` of its centre and distinct centres at least `2R` apart (squared distances,
no square roots).  `no_config` shows that the kernel-checked tables (`Certified`) leave no such
configuration:

* the quadtree (`qt_sound`) puts every used centre in the hull of a candidate mask that is
  exactly the set of points assigned to it;
* the used masks then partition the points (`Cov`), pairs of used masks with too-close hulls
  are impossible (`Cov.pair`), and every certified tuple is impossible (`tr_sound`, `Cov.tree`);
* the replayed partition search (`node_sound`) exhausts all partitions.
-/

namespace DiskCover

/-- A real point lies in a box. -/
def InBox (B : Box) (p : ℝ × ℝ) : Prop :=
  (B.a : ℝ) ≤ p.1 ∧ p.1 ≤ B.b ∧ (B.c : ℝ) ≤ p.2 ∧ p.2 ≤ B.d

/-- Squared distance in the scaled plane. -/
def sqd (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

lemma lo_comp {a b x : ℕ} {X : ℝ} (h1 : (a : ℝ) ≤ X) (h2 : X ≤ b) :
    (((a - x + (x - b) : ℕ) : ℝ)) ^ 2 ≤ (X - x) ^ 2 := by
  have hab : a ≤ b := by exact_mod_cast h1.trans h2
  rcases lt_or_ge x a with h | h
  · have : x - b = 0 := by omega
    rw [this, Nat.add_zero, Nat.cast_sub h.le]
    have : (x : ℝ) < a := by exact_mod_cast h
    nlinarith
  · rcases le_or_gt x b with h' | h'
    · have e1 : a - x = 0 := by omega
      have e2 : x - b = 0 := by omega
      rw [e1, e2]; simp; positivity
    · have : a - x = 0 := by omega
      rw [this, Nat.zero_add, Nat.cast_sub h'.le]
      have : (b : ℝ) < x := by exact_mod_cast h'
      nlinarith

lemma lo_le {B : Box} {p : ℝ × ℝ} (hp : InBox B p) (x y : ℕ) :
    (lo B x y : ℝ) ≤ sqd p (x, y) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have e1 := lo_comp (x := x) h1 h2
  have e2 := lo_comp (x := y) h3 h4
  unfold lo sqd
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ← sq, ← sq]
  linarith

lemma adist_cast (u v : ℕ) : ((adist u v : ℕ) : ℝ) = |(u : ℝ) - v| := by
  unfold adist
  rcases le_total u v with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, abs_of_nonpos (by
      have : (u : ℝ) ≤ v := by exact_mod_cast h
      linarith)]
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, abs_of_nonneg (by
      have : (v : ℝ) ≤ u := by exact_mod_cast h
      linarith)]

lemma hi_comp {a b e f : ℕ} {X Y : ℝ} (h1 : (a : ℝ) ≤ X) (h2 : X ≤ b) (h3 : (e : ℝ) ≤ Y)
    (h4 : Y ≤ f) : (X - Y) ^ 2 ≤ ((max (adist a f) (adist b e) : ℕ) : ℝ) ^ 2 := by
  rw [Nat.cast_max, adist_cast, adist_cast]
  have hA := le_abs_self ((b : ℝ) - e)
  have hB := neg_abs_le ((a : ℝ) - f)
  have m1 := le_max_left |(a : ℝ) - f| |(b : ℝ) - e|
  have m2 := le_max_right |(a : ℝ) - f| |(b : ℝ) - e|
  apply sq_le_sq'
  · linarith
  · linarith

lemma hi_ge {A B : Box} {p q : ℝ × ℝ} (hp : InBox A p) (hq : InBox B q) :
    sqd p q ≤ (hi A B : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨g1, g2, g3, g4⟩ := hq
  have e1 := hi_comp h1 h2 g1 g2
  have e2 := hi_comp h3 h4 g3 g4
  unfold hi sqd
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ← sq, ← sq]
  linarith

lemma inBox_pt (x y : ℕ) : InBox ⟨x, x, y, y⟩ ((x : ℝ), (y : ℝ)) := by
  simp [InBox]

lemma inBox_sub {A B : Box} {p : ℝ × ℝ} (h : A.sub B = true) (hp : InBox A p) : InBox B p := by
  simp only [Box.sub, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := hp
  refine ⟨le_trans (by exact_mod_cast h1) g1, le_trans g2 (by exact_mod_cast h2),
    le_trans (by exact_mod_cast h3) g3, le_trans g4 (by exact_mod_cast h4)⟩

/-- Parallelogram bound: two short steps give a short sum. -/
lemma sqd_tri {p q r : ℝ × ℝ} {D : ℝ} (h1 : sqd p q ≤ D) (h2 : sqd q r < D) :
    sqd p r < 4 * D := by
  unfold sqd at *
  nlinarith [sq_nonneg ((p.1 - q.1) - (q.1 - r.1)), sq_nonneg ((p.2 - q.2) - (q.2 - r.2))]

lemma sqd_comm (p q : ℝ × ℝ) : sqd p q = sqd q p := by unfold sqd; ring

/-! ## Binary trees -/

lemma BT.get_mem_keys {α : Type} : ∀ (t : BT α) (k : ℕ) (v : α), t.get k = some v → k ∈ t.keys
  | .leaf, _, _, h => by simp [BT.get] at h
  | .node l k' v' r, k, v, h => by
    simp only [BT.get] at h
    simp only [BT.keys, List.mem_append, List.mem_cons]
    split_ifs at h with h1 h2
    · exact Or.inl (BT.get_mem_keys l k v h)
    · exact Or.inr (Or.inr (BT.get_mem_keys r k v h))
    · exact Or.inr (Or.inl (by omega))


/-! ## Configurations and the quadtree -/

/-- Scaled centres of a putative cover: one per point, near it, distinct ones far apart. -/
structure Config (pt : BT (ℕ × ℕ)) where
  g : Fin 42 → ℝ × ℝ
  near : ∀ (j : Fin 42) (x y : ℕ), pt.get j = some (x, y) → sqd (g j) (x, y) ≤ DD
  sep : ∀ i j, g i ≠ g j → 4 * (DD : ℝ) ≤ sqd (g i) (g j)

variable {pt : BT (ℕ × ℕ)}

/-- Point `j` is assigned the centre `c`. -/
def MaskOf (cf : Config pt) (c : ℝ × ℝ) (j : ℕ) : Prop := ∃ h : j < 42, cf.g ⟨j, h⟩ = c

/-- Valid undecided entries. -/
def UndOk (pt : BT (ℕ × ℕ)) (und : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ e ∈ und, ∃ _ : e.1 < 42, pt.get e.1 = some (e.2.1, e.2.2)

lemma excl {cf : Config pt} {B : Box} {c : ℝ × ℝ} (hc : InBox B c) {j x y : ℕ}
    (hp : pt.get j = some (x, y)) (h : DD < lo B x y) : ¬ MaskOf cf c j := by
  rintro ⟨hj', hg⟩
  have h1 := cf.near ⟨j, hj'⟩ x y hp
  rw [hg] at h1
  have h2 := lo_le hc x y
  have h3 : (DD : ℝ) < lo B x y := by exact_mod_cast h
  linarith

lemma mand {cf : Config pt} {B : Box} {c : ℝ × ℝ} (hc : InBox B c) (hused : ∃ i, cf.g i = c)
    {j x y : ℕ} (hj : j < 42) (hp : pt.get j = some (x, y)) (h : hi B ⟨x, x, y, y⟩ < DD) :
    MaskOf cf c j := by
  obtain ⟨i, hi'⟩ := hused
  by_contra hn
  have hne : cf.g ⟨j, hj⟩ ≠ cf.g i := by
    intro e; exact hn ⟨hj, e.trans hi'⟩
  have h1 := cf.sep _ _ hne
  have h2 := cf.near ⟨j, hj⟩ x y hp
  have h3 := hi_ge hc (inBox_pt x y)
  have h4 : (hi B ⟨x, x, y, y⟩ : ℝ) < DD := by exact_mod_cast h
  rw [sqd_comm] at h3
  have h5 : sqd ((x : ℝ), (y : ℝ)) c < DD := lt_of_le_of_lt h3 h4
  have h6 := sqd_tri h2 h5
  rw [← hi'] at h6
  linarith

lemma upd_spec {cf : Config pt} {B : Box} {c : ℝ × ℝ} (hc : InBox B c)
    (hused : ∃ i, cf.g i = c) : ∀ (und : List (ℕ × ℕ × ℕ)) (must : ℕ), UndOk pt und →
    (∀ e ∈ (upd B must und).2, e ∈ und) ∧
    (∀ j, (upd B must und).1.testBit j → must.testBit j ∨ MaskOf cf c j) ∧
    (∀ j, MaskOf cf c j → must.testBit j ∨ j ∈ und.map (·.1) →
      (upd B must und).1.testBit j ∨ j ∈ (upd B must und).2.map (·.1))
  | [], must, _ => ⟨by simp [upd], fun j h => Or.inl (by simpa [upd] using h),
      fun j _ h => by simpa [upd] using h⟩
  | (j, x, y) :: t, must, hu => by
    have hu' : UndOk pt t := fun e he => hu e (List.mem_cons_of_mem _ he)
    obtain ⟨hj, hp⟩ := hu (j, x, y) List.mem_cons_self
    simp only at hj hp
    by_cases h1 : DD < lo B x y
    · simp only [upd, h1, ite_true]
      obtain ⟨a1, a2, a3⟩ := upd_spec hc hused t must hu'
      refine ⟨fun e he => List.mem_cons_of_mem _ (a1 e he), a2, fun j' hm hj' => a3 j' hm ?_⟩
      simp only [List.map_cons, List.mem_cons] at hj'
      rcases hj' with h | h | h
      · exact Or.inl h
      · subst h; exact absurd hm (excl hc hp h1)
      · exact Or.inr h
    · by_cases h2 : hi B ⟨x, x, y, y⟩ < DD
      · simp only [upd, h1, h2, ite_true, ite_false]
        obtain ⟨a1, a2, a3⟩ := upd_spec hc hused t (must ||| 2 ^ j) hu'
        refine ⟨fun e he => List.mem_cons_of_mem _ (a1 e he), fun j' hb => ?_,
          fun j' hm hj' => a3 j' hm ?_⟩
        · rcases a2 j' hb with h | h
          · rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
            rcases h with h | h
            · exact Or.inl h
            · subst h; exact Or.inr (mand hc hused hj hp h2)
          · exact Or.inr h
        · simp only [List.map_cons, List.mem_cons] at hj'
          rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
          rcases hj' with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h.symm)
          · exact Or.inr h
      · simp only [upd, h1, h2, ite_false]
        obtain ⟨a1, a2, a3⟩ := upd_spec hc hused t must hu'
        refine ⟨fun e he => ?_, a2, fun j' hm hj' => ?_⟩
        · simp only [List.mem_cons] at he ⊢
          rcases he with h | h
          · exact Or.inl h
          · exact Or.inr (a1 e h)
        · simp only [List.map_cons, List.mem_cons] at hj' ⊢
          rcases hj' with h | h | h
          · rcases a3 j' hm (Or.inl h) with h' | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inr h')
          · exact Or.inr (Or.inl h)
          · rcases a3 j' hm (Or.inr h) with h' | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inr h')

lemma subs_spec (p : ℕ → Prop) : ∀ l : List ℕ, ∃ z ∈ subs l, ∀ j, z.testBit j ↔ (j ∈ l ∧ p j)
  | [] => ⟨0, by simp [subs]⟩
  | j :: t => by
    classical
    obtain ⟨z, hz, hb⟩ := subs_spec p t
    by_cases hp : p j
    · refine ⟨z ||| 2 ^ j, ?_, fun i => ?_⟩
      · simp only [subs, List.mem_append, List.mem_map]
        exact Or.inr ⟨z, hz, rfl⟩
      · rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, hb]
        simp only [List.mem_cons]
        constructor
        · rintro (⟨h1, h2⟩ | h)
          · exact ⟨Or.inr h1, h2⟩
          · subst h; exact ⟨Or.inl rfl, hp⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact Or.inr h1.symm
          · exact Or.inl ⟨h1, h2⟩
    · refine ⟨z, ?_, fun i => ?_⟩
      · simp only [subs, List.mem_append]
        exact Or.inl hz
      · rw [hb]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · subst h1; exact absurd h2 hp
          · exact ⟨h1, h2⟩

/-- What the quadtree delivers for a used centre. -/
def Found (tab : BT Rec) (cf : Config pt) (c : ℝ × ℝ) : Prop :=
  ∃ k r, tab.get k = some r ∧ (∀ j, r.mask.testBit j ↔ MaskOf cf c j) ∧ InBox r.hull c

lemma leaf_sound {tab : BT Rec} {cf : Config pt} {B : Box} {c : ℝ × ℝ} (hc : InBox B c)
    (hused : ∃ i, cf.g i = c) {m : ℕ} {u : List (ℕ × ℕ × ℕ)}
    (hm : ∀ j, m.testBit j → MaskOf cf c j)
    (hu : ∀ j, MaskOf cf c j → m.testBit j ∨ j ∈ u.map (·.1))
    (h : leafOk tab B m u = true) : Found tab cf c := by
  classical
  obtain ⟨z, hz, hb⟩ := subs_spec (MaskOf cf c) (u.map (·.1))
  have hmm : ∀ j, (m ||| z).testBit j ↔ MaskOf cf c j := by
    intro j
    rw [Nat.testBit_or, Bool.or_eq_true, hb]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact hm j h
      · exact h
    · intro h
      rcases hu j h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', h⟩
  have hne : (m ||| z) ≠ 0 := by
    obtain ⟨i, hi⟩ := hused
    intro h0
    have := (hmm i.1).2 ⟨i.2, by simpa using hi⟩
    rw [h0, Nat.zero_testBit] at this
    exact Bool.false_ne_true this
  unfold leafOk at h
  rw [List.all_eq_true] at h
  have h1 := h z hz
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at h1
  unfold maskOk at h1
  split at h1
  · exact absurd h1 Bool.false_ne_true
  · rename_i k _
    split at h1
    · exact absurd h1 Bool.false_ne_true
    · rename_i r hr
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      refine ⟨k, r, hr, fun j => ?_, inBox_sub h1.2 hc⟩
      rw [h1.1]; exact hmm j

theorem qt_sound {tab : BT Rec} {cf : Config pt} {c : ℝ × ℝ} (hused : ∃ i, cf.g i = c) :
    ∀ (fuel : ℕ) (B : Box) (depth must : ℕ) (und : List (ℕ × ℕ × ℕ)),
    qt tab fuel B depth must und = true → InBox B c → UndOk pt und →
    (∀ j, must.testBit j → MaskOf cf c j) →
    (∀ j, MaskOf cf c j → must.testBit j ∨ j ∈ und.map (·.1)) → Found tab cf c
  | 0, _, _, _, _, h, _, _, _, _ => by simp [qt] at h
  | fuel + 1, B, depth, must, und, h, hc, hu, hm, hmu => by
    obtain ⟨a1, a2, a3⟩ := upd_spec hc hused und must hu
    have hm' : ∀ j, (upd B must und).1.testBit j → MaskOf cf c j := fun j hj =>
      (a2 j hj).elim (hm j) id
    have hmu' : ∀ j, MaskOf cf c j →
        (upd B must und).1.testBit j ∨ j ∈ (upd B must und).2.map (·.1) := fun j hj =>
      a3 j hj (hmu j hj)
    have hu' : UndOk pt (upd B must und).2 := fun e he => hu e (a1 e he)
    simp only [qt] at h
    split_ifs at h with hs
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨_, ⟨⟨q1, q2⟩, q3⟩, q4⟩ := h
      obtain ⟨c1, c2, c3, c4⟩ := hc
      have mx : (((B.a + B.b) / 2 : ℕ) : ℝ) = ((B.a + B.b) / 2 : ℕ) := rfl
      rcases le_total c.1 (((B.a + B.b) / 2 : ℕ) : ℝ) with hx | hx <;>
      rcases le_total c.2 (((B.c + B.d) / 2 : ℕ) : ℝ) with hy | hy
      · exact qt_sound hused fuel _ _ _ _ q1 ⟨c1, hx, c3, hy⟩ hu' hm' hmu'
      · exact qt_sound hused fuel _ _ _ _ q3 ⟨c1, hx, hy, c4⟩ hu' hm' hmu'
      · exact qt_sound hused fuel _ _ _ _ q2 ⟨hx, c2, c3, hy⟩ hu' hm' hmu'
      · exact qt_sound hused fuel _ _ _ _ q4 ⟨hx, c2, hy, c4⟩ hu' hm' hmu'
    · exact leaf_sound hc hused hm' hmu' h


/-! ## Local trees -/

lemma getD_set_of_lt {α : Type} {l : List α} {i j : ℕ} {a d : α} (hi : i < l.length) :
    (l.set i a).getD j d = if i = j then a else l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  split_ifs <;> simp_all

/-- Soundness of one local tree, for abstract local centres `cl`. -/
theorem tr_sound {pt : BT (ℕ × ℕ)} {ms : List ℕ} {n : ℕ} {cl : ℕ → ℝ × ℝ}
    (hnear : ∀ l < n, ∀ v x y, (ms.getD l 0).testBit v = true → pt.get v = some (x, y) →
      sqd (cl l) (x, y) ≤ DD)
    (hsep : ∀ l < n, ∀ l' < n, l ≠ l' → 4 * (DD : ℝ) ≤ sqd (cl l) (cl l')) :
    ∀ (fuel : ℕ) (bs : List Box) (s s' : List ℕ), bs.length = n →
      (∀ l < n, InBox (bs.getD l ⟨0, 0, 0, 0⟩) (cl l)) → tr pt ms fuel bs s = some s' → False
  | 0, _, _, _, _, _, h => by simp [tr] at h
  | _ + 1, _, [], _, _, _, h => by simp [tr] at h
  | fuel + 1, bs, w :: s, s', hl, hb, h => by
    simp only [tr] at h
    by_cases h0 : w % 4 = 0
    · -- point leaf
      rw [ite_eq_left h0] at h
      rcases hp : pt.get (w / 32) with _ | ⟨x, y⟩
      · simp [hp] at h
      simp only [hp] at h
      by_cases hc : (decide ((w / 4) % 8 < bs.length) && (ms.getD ((w / 4) % 8) 0).testBit (w / 32)
          && decide (DD < lo (bs.getD ((w / 4) % 8) ⟨0, 0, 0, 0⟩) x y)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hi, hbit⟩, hlo⟩ := hc
        rw [hl] at hi
        have e1 := hnear _ hi _ x y hbit hp
        have e2 := lo_le (hb _ hi) x y
        have e3 : (DD : ℝ) < lo (bs.getD ((w / 4) % 8) ⟨0, 0, 0, 0⟩) x y := by exact_mod_cast hlo
        linarith
      · rw [ite_eq_right hc] at h; exact absurd h (by simp)
    rw [ite_eq_right h0] at h
    by_cases h1 : w % 4 = 1
    · -- pair leaf
      rw [ite_eq_left h1] at h
      by_cases hc : (decide ((w / 4) % 8 < bs.length) && decide (w / 32 < bs.length) &&
          ((w / 4) % 8 != w / 32) && decide (hi (bs.getD ((w / 4) % 8) ⟨0, 0, 0, 0⟩)
            (bs.getD (w / 32) ⟨0, 0, 0, 0⟩) < 4 * DD)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
        obtain ⟨⟨⟨hI, hv⟩, hne⟩, hhi⟩ := hc
        rw [hl] at hI hv
        have e1 := hsep _ hI _ hv hne
        have e2 := hi_ge (hb _ hI) (hb _ hv)
        have e3 : (hi (bs.getD ((w / 4) % 8) ⟨0, 0, 0, 0⟩) (bs.getD (w / 32) ⟨0, 0, 0, 0⟩) : ℝ) <
            4 * DD := by exact_mod_cast hhi
        linarith
      · rw [ite_eq_right hc] at h; exact absurd h (by simp)
    rw [ite_eq_right h1] at h
    by_cases h2 : w % 4 = 2
    · rw [ite_eq_left h2] at h
      split at h
      · simp at h
      rename_i _ s'' h1'
      set i := (w / 4) % 8
      set v := w / 32
      set B := bs.getD i ⟨0, 0, 0, 0⟩
      by_cases hi : i < n
      · have hbi := hb i hi
        rcases le_total (cl i).1 (v : ℝ) with hx | hx
        · refine tr_sound hnear hsep fuel _ _ _ (by simp [hl]) (fun l hl' => ?_) h1'
          rw [getD_set_of_lt (by omega)]
          split_ifs with he
          · subst he; exact ⟨hbi.1, hx, hbi.2.2⟩
          · exact hb l hl'
        · refine tr_sound hnear hsep fuel _ _ _ (by simp [hl]) (fun l hl' => ?_) h
          rw [getD_set_of_lt (by omega)]
          split_ifs with he
          · subst he; exact ⟨hx, hbi.2.1, hbi.2.2⟩
          · exact hb l hl'
      · rw [List.set_eq_of_length_le (by omega)] at h1'
        exact tr_sound hnear hsep fuel _ _ _ hl hb h1'
    · rw [ite_eq_right h2] at h
      split at h
      · simp at h
      rename_i _ s'' h1'
      set i := (w / 4) % 8
      set v := w / 32
      set B := bs.getD i ⟨0, 0, 0, 0⟩
      by_cases hi : i < n
      · have hbi := hb i hi
        rcases le_total (cl i).2 (v : ℝ) with hy | hy
        · refine tr_sound hnear hsep fuel _ _ _ (by simp [hl]) (fun l hl' => ?_) h1'
          rw [getD_set_of_lt (by omega)]
          split_ifs with he
          · subst he; exact ⟨hbi.1, hbi.2.1, hbi.2.2.1, hy⟩
          · exact hb l hl'
        · refine tr_sound hnear hsep fuel _ _ _ (by simp [hl]) (fun l hl' => ?_) h
          rw [getD_set_of_lt (by omega)]
          split_ifs with he
          · subst he; exact ⟨hbi.1, hbi.2.1, hy, hbi.2.2.2⟩
          · exact hb l hl'
      · rw [List.set_eq_of_length_le (by omega)] at h1'
        exact tr_sound hnear hsep fuel _ _ _ hl hb h1'


/-! ## Covers by candidate masks -/

/-- The masks actually used by a configuration, with their centres. -/
structure Cov (tab : BT Rec) (cf : Config pt) where
  S : Set ℕ
  cen : ℕ → ℝ × ℝ
  hrec : ∀ k ∈ S, ∃ r, tab.get k = some r
  hfound : ∀ k ∈ S, ∀ r, tab.get k = some r →
    (∀ j, r.mask.testBit j ↔ MaskOf cf (cen k) j) ∧ InBox r.hull (cen k)
  hinj : ∀ k ∈ S, ∀ k' ∈ S, cen k = cen k' → k = k'
  hused : ∀ k ∈ S, ∃ i, cf.g i = cen k
  hcover : ∀ i : Fin 42, ∃ k ∈ S, cen k = cf.g i

/-- Records of a list of numbers, pointwise. -/
lemma recsOf_spec {tab : BT Rec} : ∀ (ids : List ℕ) (rs : List Rec), recsOf tab ids = some rs →
    rs.length = ids.length ∧ ∀ l < ids.length, tab.get (ids.getD l 0) = rs[l]?
  | [], rs, h => by simp [recsOf] at h; subst h; simp
  | k :: t, rs, h => by
    simp only [recsOf] at h
    split at h
    · rename_i r rs' h1 h2
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨e1, e2⟩ := recsOf_spec t rs' h2
      refine ⟨by simp [e1], fun l hl => ?_⟩
      cases l with
      | zero => simpa using h1
      | succ l => simpa using e2 l (by simpa using hl)
    · simp at h

lemma testBit_bitsOf : ∀ (l : List ℕ) (k : ℕ), (bitsOf l).testBit k = true → k ∈ l
  | [], k, h => by simp [bitsOf] at h
  | p :: t, k, h => by
    simp only [bitsOf, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (testBit_bitsOf t k h)

lemma testBit_ovl (supp : BT ℕ) : ∀ (l : List ℕ) (k : ℕ), (ovl supp l).testBit k = true →
    ∃ j ∈ l, ((supp.get j).getD 0).testBit k = true
  | [], k, h => by simp [ovl] at h
  | p :: t, k, h => by
    simp only [ovl, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨j, hj, h'⟩ := testBit_ovl supp t k h
      exact ⟨j, List.mem_cons_of_mem _ hj, h'⟩

lemma allIn_spec (C : ℕ) : ∀ (l : List ℕ), allIn C l = true → ∀ k ∈ l, C.testBit k = true
  | [], _ => by simp
  | k :: t, h => by
    simp only [allIn, Bool.and_eq_true] at h
    intro k' hk'
    rcases List.mem_cons.1 hk' with e | e
    · exact e ▸ h.1
    · exact allIn_spec C t h.2 k' e

section cov
variable {tab : BT Rec} {cf : Config pt} (cv : Cov tab cf)
include cv

lemma Cov.sep {k k' : ℕ} (hk : k ∈ cv.S) (hk' : k' ∈ cv.S) (hne : k ≠ k') :
    4 * (DD : ℝ) ≤ sqd (cv.cen k) (cv.cen k') := by
  obtain ⟨i, hi⟩ := cv.hused k hk
  obtain ⟨i', hi'⟩ := cv.hused k' hk'
  rw [← hi, ← hi']
  apply cf.sep
  rw [hi, hi']
  exact fun h => hne (cv.hinj k hk k' hk' h)

lemma Cov.near {k : ℕ} (hk : k ∈ cv.S) {r : Rec} (hr : tab.get k = some r) {v x y : ℕ}
    (hb : r.mask.testBit v = true) (hp : pt.get v = some (x, y)) :
    sqd (cv.cen k) (x, y) ≤ DD := by
  obtain ⟨hv, hg⟩ := ((cv.hfound k hk r hr).1 v).1 hb
  have := cf.near ⟨v, hv⟩ x y hp
  rwa [hg] at this

lemma Cov.lt42 {k : ℕ} (hk : k ∈ cv.S) {r : Rec} (hr : tab.get k = some r) {j : ℕ}
    (hb : r.mask.testBit j = true) : j < 42 :=
  (((cv.hfound k hk r hr).1 j).1 hb).1

lemma Cov.uniq {k k' : ℕ} (hk : k ∈ cv.S) (hk' : k' ∈ cv.S) {r r' : Rec}
    (hr : tab.get k = some r) (hr' : tab.get k' = some r') {j : ℕ}
    (hb : r.mask.testBit j = true) (hb' : r'.mask.testBit j = true) : k = k' := by
  obtain ⟨h1, g1⟩ := ((cv.hfound k hk r hr).1 j).1 hb
  obtain ⟨h2, g2⟩ := ((cv.hfound k' hk' r' hr').1 j).1 hb'
  exact cv.hinj k hk k' hk' (g1.symm.trans g2)

lemma Cov.exists {j : ℕ} (hj : j < 42) :
    ∃ k ∈ cv.S, ∃ r, tab.get k = some r ∧ r.mask.testBit j = true := by
  obtain ⟨k, hk, hc⟩ := cv.hcover ⟨j, hj⟩
  obtain ⟨r, hr⟩ := cv.hrec k hk
  exact ⟨k, hk, r, hr, ((cv.hfound k hk r hr).1 j).2 ⟨hj, hc.symm⟩⟩

lemma Cov.pair {k k' : ℕ} (hk : k ∈ cv.S) (hk' : k' ∈ cv.S) (hne : k ≠ k') {r r' : Rec}
    (hr : tab.get k = some r) (hr' : tab.get k' = some r') (h : hi r.hull r'.hull < 4 * DD) :
    False := by
  have e1 := cv.sep hk hk' hne
  have e2 := hi_ge (cv.hfound k hk r hr).2 (cv.hfound k' hk' r' hr').2
  have e3 : (hi r.hull r'.hull : ℝ) < 4 * DD := by exact_mod_cast h
  linarith

/-- A verified local tree refutes its tuple. -/
theorem Cov.tree {ptT : BT (ℕ × ℕ)} (hpt : ptT = pt) {ids s : List ℕ}
    (h : treeOk tab ptT ids s = true) : ¬ ∀ k ∈ ids, k ∈ cv.S := by
  subst hpt
  intro hS
  unfold treeOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hnd, h⟩ := h
  have hnd : ids.Nodup := by simpa using hnd
  split at h
  · exact absurd h (by simp)
  rename_i rs hrs
  simp only [beq_iff_eq] at h
  obtain ⟨hlen, hget⟩ := recsOf_spec (tab := tab) ids rs hrs
  have hmem : ∀ l < ids.length, ids.getD l 0 ∈ cv.S := fun l hl => hS _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl)
  refine tr_sound (n := ids.length) (cl := fun l => cv.cen (ids.getD l 0)) ?_ ?_ 200 _ s [] (by
    simp [hlen]) ?_ h
  · intro l hl v x y hb hp
    have hr := hget l hl
    rw [List.getElem?_eq_getElem (by omega)] at hr
    have : (rs.map (·.mask)).getD l 0 = rs[l].mask := by
      rw [List.getD_eq_getElem?_getD]; simp [List.getElem?_eq_getElem (show l < rs.length by omega)]
    rw [this] at hb
    exact cv.near (hmem l hl) hr hb hp
  · intro l hl l' hl' hne
    apply cv.sep (hmem l hl) (hmem l' hl')
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hl']
    simp only [Option.getD_some]
    exact fun e => hne ((List.Nodup.getElem_inj_iff hnd).1 e)
  · intro l hl
    have hr := hget l hl
    rw [List.getElem?_eq_getElem (by omega)] at hr
    have : (rs.map (·.hull)).getD l ⟨0, 0, 0, 0⟩ = rs[l].hull := by
      rw [List.getD_eq_getElem?_getD]; simp [List.getElem?_eq_getElem (show l < rs.length by omega)]
    rw [this]
    exact (cv.hfound _ (hmem l hl) _ hr).2

/-! ## The partition search -/

/-- Search invariant: chosen masks are used, `U` is the set of points they leave uncovered,
and every used mask not yet chosen is still live. -/
def Inv (U L C : ℕ) : Prop :=
  (∀ k, C.testBit k = true → k ∈ cv.S) ∧
  (∀ j, U.testBit j = true ↔
    (j < 42 ∧ ¬ ∃ k r, C.testBit k = true ∧ tab.get k = some r ∧ r.mask.testBit j = true)) ∧
  (∀ k ∈ cv.S, C.testBit k = false → L.testBit k = true)

/-- Global facts about the tables used by the search. -/
structure Tables (tab : BT Rec) (supp : BT ℕ) (tup : BT (List ℕ)) (S : Set ℕ) : Prop where
  supp : ∀ j < 42, ∃ sj, supp.get j = some sj ∧
    ∀ k r, tab.get k = some r → (sj.testBit k = true ↔ r.mask.testBit j = true)
  pts : ∀ k r, tab.get k = some r → ∀ j ∈ r.pts, r.mask.testBit j = true
  part : ∀ k r, tab.get k = some r → ∀ p ∈ r.partners,
    p ≠ k ∧ ∃ r', tab.get p = some r' ∧ hi r.hull r'.hull < 4 * DD
  tup : ∀ t ids, tup.get t = some ids → ¬ ∀ k ∈ ids, k ∈ S

variable {supp : BT ℕ} {tup : BT (List ℕ)}

/-- The new state after choosing a used mask still satisfies the invariant. -/
lemma Inv.step (ht : Tables tab supp tup cv.S) {U L C i : ℕ} {r : Rec} (hI : Inv cv U L C)
    (hi : i ∈ cv.S) (hC : C.testBit i = false) (hr : tab.get i = some r)
    (hsub : (r.mask &&& U == r.mask) = true) :
    Inv cv (U ^^^ r.mask) (L ^^^ (L &&& (ovl supp r.pts ||| bitsOf r.partners))) (C ||| 2 ^ i) := by
  obtain ⟨ha, hb, hc⟩ := hI
  have hsub' : ∀ j, r.mask.testBit j = true → U.testBit j = true := by
    intro j hj
    have := congrArg (fun z => z.testBit j) (beq_iff_eq.1 hsub)
    simp only [Nat.testBit_and, hj, Bool.true_and] at this
    exact this
  refine ⟨fun k hk => ?_, fun j => ?_, fun k hk hk' => ?_⟩
  · simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hk
    rcases hk with hk | hk
    · exact ha k hk
    · exact hk ▸ hi
  · rw [Nat.testBit_xor]
    have hbj := hb j
    constructor
    · intro h
      have hU : U.testBit j = true := by
        cases hU : U.testBit j
        · cases hm : r.mask.testBit j
          · rw [hU, hm] at h; exact absurd h (by decide)
          · have := hsub' j hm; rw [hU] at this; exact absurd this (by decide)
        · rfl
      have hm : r.mask.testBit j = false := by
        cases hm : r.mask.testBit j
        · rfl
        · rw [hU, hm] at h; exact absurd h (by decide)
      obtain ⟨h42, hn⟩ := hbj.1 hU
      refine ⟨h42, ?_⟩
      rintro ⟨k, r', hk, hr', hb'⟩
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hk
      rcases hk with hk | hk
      · exact hn ⟨k, r', hk, hr', hb'⟩
      · subst hk
        rw [hr] at hr'
        cases hr'
        rw [hm] at hb'
        exact Bool.false_ne_true hb'
    · rintro ⟨h42, hn⟩
      have hm : r.mask.testBit j = false := by
        cases hm : r.mask.testBit j
        · rfl
        · exact absurd ⟨i, r, by simp, hr, hm⟩ hn
      have hU : U.testBit j = true := by
        refine hbj.2 ⟨h42, fun ⟨k, r', hk, hr', hb'⟩ => hn ⟨k, r', ?_, hr', hb'⟩⟩
        simp [Nat.testBit_or, hk]
      rw [hU, hm]; rfl
  · have hki : k ≠ i := by
      rintro rfl
      simp [Nat.testBit_or] at hk'
    have hkC : C.testBit k = false := by
      simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hk'
      exact hk'.1
    have hL := hc k hk hkC
    obtain ⟨rk, hrk⟩ := cv.hrec k hk
    have hX : (ovl supp r.pts ||| bitsOf r.partners).testBit k = false := by
      rw [Nat.testBit_or, Bool.or_eq_false_iff]
      constructor
      · cases h : (ovl supp r.pts).testBit k
        · rfl
        · exfalso
          obtain ⟨j, hj, hjk⟩ := testBit_ovl supp _ k h
          have hmj := ht.pts i r hr j hj
          have h42 := cv.lt42 hi hr hmj
          obtain ⟨sj, hsj, hsj'⟩ := ht.supp j h42
          rw [hsj, Option.getD_some] at hjk
          have := (hsj' k rk hrk).1 hjk
          exact hki (cv.uniq hk hi hrk hr this hmj)
      · cases h : (bitsOf r.partners).testBit k
        · rfl
        · exfalso
          have hp := testBit_bitsOf _ k h
          obtain ⟨-, r', hr', hlt⟩ := ht.part i r hr k hp
          exact cv.pair hi hk (Ne.symm hki) hr hr' hlt
    rw [Nat.testBit_xor, Nat.testBit_and, hX, hL]
    rfl

/-- Kids loop soundness. -/
lemma kids_sound (ht : Tables tab supp tup cv.S)
    (rec : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ))
    (hrec : ∀ U' L' C' s1 s1', rec U' L' C' s1 = some s1' → Inv cv U' L' C' → False)
    {U L C : ℕ} (hI : Inv cv U L C) :
    ∀ (n K : ℕ) (s : List ℕ) (K' : ℕ) (s' : List ℕ),
      kids tab supp tup rec U L C n K s = some (K', s') →
      ∀ i, K'.testBit i = true → K.testBit i = true ∨ (i ∈ cv.S → C.testBit i = false → False)
  | 0, K, s, K', s', h, i, hi => by
    simp only [kids, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact Or.inl hi
  | n + 1, K, [], K', s', h, i, hi => by simp [kids] at h
  | n + 1, K, [_], K', s', h, i, hi => by simp [kids] at h
  | n + 1, K, i0 :: tag :: s, K', s', h, i, hi => by
    simp only [kids] at h
    split at h
    · simp at h
    rename_i r hr
    have step : ∀ s'', kids tab supp tup rec U L C n (K ||| 2 ^ i0) s'' = some (K', s') →
        (i0 ∈ cv.S → C.testBit i0 = false → False) →
        K.testBit i = true ∨ (i ∈ cv.S → C.testBit i = false → False) := by
      intro s'' hk hkid
      rcases kids_sound ht rec hrec hI n _ s'' K' s' hk i hi with h' | h'
      · simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
          decide_eq_true_eq] at h'
        rcases h' with h' | h'
        · exact Or.inl h'
        · exact Or.inr (h' ▸ hkid)
      · exact Or.inr h'
    by_cases htag : tag = 0
    · rw [ite_eq_left htag] at h
      by_cases hs : (r.mask &&& U == r.mask) = true
      · rw [ite_eq_left hs] at h
        split at h
        · simp at h
        rename_i s'' hs''
        exact step s'' h (fun hS hC => hrec _ _ _ _ _ hs'' (Inv.step cv ht hI hS hC hr hs))
      · rw [ite_eq_right hs] at h; simp at h
    · rw [ite_eq_right htag] at h
      split at h
      · simp at h
      rename_i ids hids
      by_cases ha : allIn (C ||| 2 ^ i0) ids = true
      · rw [ite_eq_left ha] at h
        refine step s h (fun hS _ => ht.tup _ ids hids (fun k hk => ?_))
        have := allIn_spec _ ids ha k hk
        simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
          decide_eq_true_eq] at this
        rcases this with h' | h'
        · exact hI.1 k h'
        · exact h' ▸ hS
      · rw [ite_eq_right ha] at h; simp at h

/-- Search soundness: an accepted search refutes every state satisfying the invariant. -/
theorem node_sound (ht : Tables tab supp tup cv.S) :
    ∀ (fuel U L C : ℕ) (s s' : List ℕ),
      node tab supp tup fuel U L C s = some s' → Inv cv U L C → False
  | 0, _, _, _, _, _, h, _ => by simp [node] at h
  | fuel + 1, U, L, C, [], s', h, _ => by simp [node] at h
  | fuel + 1, U, L, C, [_], s', h, _ => by simp [node] at h
  | fuel + 1, U, L, C, j :: n :: s, s', h, hI => by
    simp only [node] at h
    by_cases hj : (decide (j < 42) && U.testBit j) = true
    · rw [ite_eq_left hj] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      split at h
      · simp at h
      rename_i sj hsj
      split at h
      · simp at h
      rename_i K s'' hk
      by_cases hc : ((L &&& sj) &&& K == L &&& sj) = true
      · obtain ⟨k, hkS, r, hr, hbit⟩ := cv.exists hj.1
        have hCk : C.testBit k = false := by
          cases hC : C.testBit k
          · rfl
          · exfalso
            exact ((hI.2.1 j).1 hj.2).2 ⟨k, r, hC, hr, hbit⟩
        have hLk := hI.2.2 k hkS hCk
        obtain ⟨sj', hsj', hsjk⟩ := ht.supp j hj.1
        rw [hsj] at hsj'
        cases hsj'
        have hsk := (hsjk k r hr).2 hbit
        have hKk : K.testBit k = true := by
          have := congrArg (fun z => z.testBit k) (beq_iff_eq.1 hc)
          simp only [Nat.testBit_and, hLk, hsk, Bool.true_and] at this
          exact this
        rcases kids_sound cv ht _ (fun U' L' C' s1 s1' h1 h2 =>
            node_sound ht fuel U' L' C' s1 s1' h1 h2) hI n 0 s K s'' hk k hKk with h' | h'
        · simp at h'
        · exact h' hkS hCk
      · rw [ite_eq_right hc] at h; simp at h
    · rw [ite_eq_right hj] at h; simp at h

end cov


/-! ## From the quadtree to a cover by candidate masks -/

theorem cov_exists {tab : BT Rec} (cf : Config pt) (hf : ∀ i, Found tab cf (cf.g i)) :
    Nonempty (Cov tab cf) := by
  classical
  let kC : ℝ × ℝ → ℕ := fun c => if h : Found tab cf c then h.choose else 0
  have kspec : ∀ i, ∃ r, tab.get (kC (cf.g i)) = some r ∧
      (∀ j, r.mask.testBit j ↔ MaskOf cf (cf.g i) j) ∧ InBox r.hull (cf.g i) := by
    intro i
    have h := hf i
    simp only [kC, dite_eq_left h]
    exact h.choose_spec
  let S : Set ℕ := {k | ∃ i, kC (cf.g i) = k}
  let cen : ℕ → ℝ × ℝ := fun k => if h : ∃ i, kC (cf.g i) = k then cf.g h.choose else 0
  have cen_spec : ∀ k ∈ S, ∃ i, kC (cf.g i) = k ∧ cen k = cf.g i := by
    intro k hk
    exact ⟨hk.choose, hk.choose_spec, dite_eq_left hk⟩
  -- two points sharing a mask number share a centre
  have same : ∀ i i', kC (cf.g i) = kC (cf.g i') → cf.g i = cf.g i' := by
    intro i i' e
    obtain ⟨r, hr, hm, -⟩ := kspec i
    obtain ⟨r', hr', hm', -⟩ := kspec i'
    rw [e, hr'] at hr
    cases hr
    obtain ⟨hlt, hh⟩ := (hm' i.1).1 ((hm i.1).2 ⟨i.2, rfl⟩)
    simpa using hh
  refine ⟨{ S := S, cen := cen, hrec := ?_, hfound := ?_, hinj := ?_, hused := ?_,
              hcover := ?_ }⟩
  · rintro k ⟨i, rfl⟩
    obtain ⟨r, hr, -⟩ := kspec i
    exact ⟨r, hr⟩
  · intro k hk r hr
    obtain ⟨i, rfl, hc⟩ := cen_spec k hk
    obtain ⟨r', hr', hm, hb⟩ := kspec i
    rw [hr] at hr'
    cases hr'
    rw [hc]
    exact ⟨hm, hb⟩
  · intro k hk k' hk' e
    obtain ⟨i, rfl, hc⟩ := cen_spec k hk
    obtain ⟨i', rfl, hc'⟩ := cen_spec k' hk'
    rw [hc, hc'] at e
    rw [e]
  · intro k hk
    obtain ⟨i, -, hc⟩ := cen_spec k hk
    exact ⟨i, hc.symm⟩
  · intro i
    refine ⟨kC (cf.g i), ⟨i, rfl⟩, ?_⟩
    obtain ⟨i', e, hc⟩ := cen_spec _ ⟨i, rfl⟩
    rw [hc]
    exact same i' i e

/-! ## Kernel-checkable global tables -/

/-- Masks containing point `j`, recomputed from the table. -/
def suppOf (tab : BT Rec) (l : List ℕ) (j : ℕ) : ℕ :=
  l.foldr (fun k acc => match tab.get k with
    | some r => if r.mask.testBit j then acc ||| 2 ^ k else acc
    | none => acc) 0

lemma suppOf_spec (tab : BT Rec) (j : ℕ) : ∀ (l : List ℕ) (k : ℕ),
    (suppOf tab l j).testBit k = true ↔ k ∈ l ∧ ∃ r, tab.get k = some r ∧ r.mask.testBit j = true
  | [], k => by simp [suppOf]
  | k0 :: t, k => by
    have ih := suppOf_spec tab j t k
    simp only [suppOf] at ih ⊢
    rw [List.foldr_cons]
    split
    · rename_i r hr
      split_ifs with hb
      · rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
        constructor
        · rintro (⟨h1, h2⟩ | h)
          · exact ⟨List.mem_cons_of_mem _ h1, h2⟩
          · subst h; exact ⟨List.mem_cons_self, r, hr, hb⟩
        · rintro ⟨h1, h2⟩
          rcases List.mem_cons.1 h1 with e | e
          · exact Or.inr e.symm
          · exact Or.inl ⟨e, h2⟩
      · rw [ih]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
        · rintro ⟨h1, r', hr', hb'⟩
          rcases List.mem_cons.1 h1 with e | e
          · subst e; rw [hr] at hr'; cases hr'; exact absurd hb' (by simpa using hb)
          · exact ⟨e, r', hr', hb'⟩
    · rename_i hr
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rintro ⟨h1, r', hr', hb'⟩
        rcases List.mem_cons.1 h1 with e | e
        · subst e; rw [hr] at hr'; cases hr'
        · exact ⟨e, r', hr', hb'⟩

/-- The point-to-masks table agrees with the mask table. -/
def suppCheck (tab : BT Rec) (supp : BT ℕ) (n : ℕ) : Bool :=
  (List.range 42).all fun j => supp.get j == some (suppOf tab (List.range n) j)

/-- One record: its listed bits are mask bits and its partners are certified too close. -/
def recCheck (tab : BT Rec) (k : ℕ) : Bool :=
  match tab.get k with
  | none => true
  | some r => r.pts.all (fun j => r.mask.testBit j) &&
      r.partners.all fun p => p != k && match tab.get p with
        | some r' => decide (hi r.hull r'.hull < 4 * DD)
        | none => false

/-- A tree entry `(t, stream)` refutes tuple `t`. -/
def entOk (tab : BT Rec) (pt : BT (ℕ × ℕ)) (tup : BT (List ℕ)) (p : ℕ × List ℕ) : Bool :=
  match tup.get p.1 with
  | some ids => treeOk tab pt ids p.2
  | none => false

/-! ## The abstract theorem -/

/-- Everything the kernel checks, as hypotheses. -/
structure Certified (tab : BT Rec) (supp : BT ℕ) (tup : BT (List ℕ)) (pt : BT (ℕ × ℕ))
    (und : List (ℕ × ℕ × ℕ)) (n : ℕ) (trees : List (ℕ × List ℕ)) (stream : List ℕ) : Prop where
  hqt : qt tab 30 ⟨0, 268435456, 0, 268435456⟩ 0 0 und = true
  hund : UndOk pt und
  hundAll : ∀ j < 42, j ∈ und.map (·.1)
  hptRange : ∀ j < 42, ∃ x y, pt.get j = some (x, y) ∧
    65536000 ≤ x ∧ x + 65536000 ≤ 268435456 ∧ 65536000 ≤ y ∧ y + 65536000 ≤ 268435456
  hkeys : tab.keys = List.range n
  hsupp : suppCheck tab supp n = true
  hrecs : (List.range n).all (recCheck tab) = true
  htupKeys : tup.keys = trees.map (·.1)
  htrees : ∀ p ∈ trees, entOk tab pt tup p = true
  hsearch : node tab supp tup 50 (2 ^ 42 - 1) (2 ^ n - 1) 0 stream = some []

lemma root_box (cf : Config pt) {x y : ℕ} (i : Fin 42) (hp : pt.get i = some (x, y))
    (h1 : 65536000 ≤ x) (h2 : x + 65536000 ≤ 268435456) (h3 : 65536000 ≤ y)
    (h4 : y + 65536000 ≤ 268435456) : InBox ⟨0, 268435456, 0, 268435456⟩ (cf.g i) := by
  have hn := cf.near i x y hp
  unfold sqd DD at hn
  rw [Nat.cast_mul] at hn
  have g1 : (65536000 : ℝ) ≤ x := by exact_mod_cast h1
  have g2 : (x : ℝ) + 65536000 ≤ 268435456 := by exact_mod_cast h2
  have g3 : (65536000 : ℝ) ≤ y := by exact_mod_cast h3
  have g4 : (y : ℝ) + 65536000 ≤ 268435456 := by exact_mod_cast h4
  have s1 := sq_nonneg ((cf.g i).1 - x)
  have s2 := sq_nonneg ((cf.g i).2 - y)
  have hR : ((65536000 : ℕ) : ℝ) * ((65536000 : ℕ) : ℝ) = (65536000 : ℝ) ^ 2 := by
    rw [sq]; norm_num
  have e1 : ((cf.g i).1 - x) ^ 2 ≤ 65536000 ^ 2 := by linarith
  have e2 : ((cf.g i).2 - y) ^ 2 ≤ 65536000 ^ 2 := by linarith
  have a1 := abs_le_of_sq_le_sq' e1 (by norm_num)
  have a2 := abs_le_of_sq_le_sq' e2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- The certificate refutes every configuration. -/
theorem no_config {tab : BT Rec} {supp : BT ℕ} {tup : BT (List ℕ)} {und : List (ℕ × ℕ × ℕ)}
    {n : ℕ} {trees : List (ℕ × List ℕ)} {stream : List ℕ}
    (hc : Certified tab supp tup pt und n trees stream) (cf : Config pt) : False := by
  -- every centre is found by the quadtree
  have hf : ∀ i, Found tab cf (cf.g i) := by
    intro i
    obtain ⟨x, y, hp, h1, h2, h3, h4⟩ := hc.hptRange i.1 i.2
    refine qt_sound ⟨i, rfl⟩ 30 _ 0 0 und hc.hqt (root_box cf i hp h1 h2 h3 h4) hc.hund
      (fun j h => by simp at h) (fun j hj => Or.inr (hc.hundAll j hj.1))
  obtain ⟨cv⟩ := cov_exists cf hf
  have hkeys : ∀ k r, tab.get k = some r → k < n := by
    intro k r hr
    have := BT.get_mem_keys tab k r hr
    rw [hc.hkeys, List.mem_range] at this
    exact this
  have hrecs : ∀ k r, tab.get k = some r → recCheck tab k = true := by
    intro k r hr
    have := hc.hrecs
    rw [List.all_eq_true] at this
    exact this k (List.mem_range.2 (hkeys k r hr))
  have ht : Tables tab supp tup cv.S := by
    refine ⟨fun j hj => ?_, fun k r hr j hj => ?_, fun k r hr p hp => ?_, fun t ids h => ?_⟩
    · have := hc.hsupp
      unfold suppCheck at this
      rw [List.all_eq_true] at this
      have e := beq_iff_eq.1 (this j (List.mem_range.2 hj))
      refine ⟨_, e, fun k r hr => ?_⟩
      rw [suppOf_spec]
      constructor
      · rintro ⟨-, r', hr', hb⟩
        rw [hr] at hr'; cases hr'; exact hb
      · intro hb; exact ⟨List.mem_range.2 (hkeys k r hr), r, hr, hb⟩
    · have := hrecs k r hr
      simp only [recCheck, hr, Bool.and_eq_true, List.all_eq_true] at this
      exact this.1 j hj
    · have := hrecs k r hr
      simp only [recCheck, hr, Bool.and_eq_true, List.all_eq_true] at this
      have h2 := this.2 p hp
      simp only [bne_iff_ne, ne_eq] at h2
      obtain ⟨hne, h3⟩ := h2
      refine ⟨hne, ?_⟩
      split at h3
      · rename_i r' hr'
        exact ⟨r', hr', by simpa using h3⟩
      · exact absurd h3 (by simp)
    · have hk := BT.get_mem_keys tup t ids h
      rw [hc.htupKeys, List.mem_map] at hk
      obtain ⟨p, hp, rfl⟩ := hk
      have := hc.htrees p hp
      simp only [entOk, h] at this
      exact cv.tree rfl this
  refine node_sound cv ht 50 _ _ _ _ _ hc.hsearch ⟨?_, fun j => ?_, fun k hk _ => ?_⟩
  · intro k hk; simp at hk
  · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
    simp
  · obtain ⟨r, hr⟩ := cv.hrec k hk
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
    exact hkeys k r hr

end DiskCover
