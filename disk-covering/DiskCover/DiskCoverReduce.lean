import DiskCover.DiskCoverTables

/-!
# From families of disks to centre assignments, and from the plane to scaled integers

* `noSep_of_cert`: any kernel certificate over the scaled point table `ptT` proves
  `NoSeparatedAssignment`.
* `notCoverableClosed_of_noSep`, `notCoverableOpen_of_closed`: families of disks over an
  arbitrary index type reduce to centre assignments.
* `sigma_of_open`, `sigmaSSup_of_sigma`: the source's σ.
* `positiveControl`: three explicit disks cover the points without the last one.
-/

namespace DiskCover

open Metric

lemma dist_sq_E (x y : E) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma P_apply (j : Fin 42) : P j 0 = ((pts j).1 : ℝ) / 1000 ∧ P j 1 = ((pts j).2 : ℝ) / 1000 := by
  simp [P]

/-- The scaled point table as reals. -/
lemma ptT_spec (j : Fin 42) : ∃ x y : ℕ, ptT.get j = some (x, y) ∧
    (x : ℝ) = 65536 * (pts j).1 + 134217728 ∧ (y : ℝ) = 65536 * (pts j).2 + 134217728 := by
  have h := ptT_ok
  rw [List.all_eq_true] at h
  have h' := h j (List.mem_finRange j)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  refine ⟨_, _, h3, ?_, ?_⟩
  · have : (((65536 * (pts j).1 + 134217728).toNat : ℤ) : ℝ) = ((65536 * (pts j).1 + 134217728 : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg h1]
    push_cast at this ⊢
    exact this
  · have : (((65536 * (pts j).2 + 134217728).toNat : ℤ) : ℝ) = ((65536 * (pts j).2 + 134217728 : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg h2]
    push_cast at this ⊢
    exact this

/-- Scaled centre of a point of the plane. -/
noncomputable def scale (z : E) : ℝ × ℝ := (65536000 * z 0 + 134217728, 65536000 * z 1 + 134217728)

lemma sqd_scale (z w : E) : sqd (scale z) (scale w) = 65536000 ^ 2 * dist z w ^ 2 := by
  rw [dist_sq_E]; unfold sqd scale; ring

lemma scale_inj {z w : E} (h : scale z = scale w) : z = w := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [scale] at h1 h2
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; linarith
  · simp only [Fin.mk_one, Fin.isValue]; linarith

/-- A certificate over `ptT` proves the main statement. -/
theorem noSep_of_cert {supp : BT ℕ} {tup : BT (List ℕ)} {und : List (ℕ × ℕ × ℕ)} {n : ℕ}
    {trees : List (ℕ × List ℕ)} {stream : List ℕ}
    (hc : Certified tab supp tup ptT und n trees stream) : NoSeparatedAssignment := by
  intro f hsep
  by_contra hno
  push Not at hno
  refine no_config hc ⟨fun j => scale (f j), fun j x y hp => ?_, fun i j hne => ?_⟩
  · obtain ⟨x', y', hp', hx, hy⟩ := ptT_spec j
    rw [hp] at hp'
    simp only [Option.some.injEq, Prod.mk.injEq] at hp'
    obtain ⟨rfl, rfl⟩ := hp'
    have hd := hno j
    have hd2 : dist (P j) (f j) ^ 2 ≤ 1 := by
      have := dist_nonneg (x := P j) (y := f j)
      nlinarith
    rw [dist_sq_E, (P_apply j).1, (P_apply j).2] at hd2
    unfold sqd scale DD
    rw [hx, hy]
    push_cast
    nlinarith
  · have hne' : f i ≠ f j := fun e => hne (by rw [e])
    have hd := hsep i j hne'
    rw [sqd_scale]
    unfold DD
    push_cast
    nlinarith

/-- Two disjoint open unit disks have centres at least 2 apart. -/
lemma two_le_of_disjoint {x y : E} (h : Disjoint (ball x 1) (ball y 1)) : 2 ≤ dist x y := by
  have := (disjoint_ball_ball_iff (x := x) (y := y) one_pos one_pos).1 h
  linarith

/-- Closed unit disks with disjoint interiors, over any index type, reduce to the main
statement. -/
theorem notCoverableClosed_of_noSep (h : NoSeparatedAssignment) : NotCoverableClosed.{u} := by
  intro ι c hdisj hcov
  have hmem : ∀ i, ∃ a, P i ∈ closedBall (c a) 1 := fun i =>
    Set.mem_iUnion.1 (hcov (Set.mem_range_self i))
  choose a ha using hmem
  obtain ⟨i, hi⟩ := h (fun i => c (a i)) (fun i j hne => by
    have hne' : a i ≠ a j := fun e => hne (by rw [e])
    have hd : Disjoint (interior (closedBall (c (a i)) 1)) (interior (closedBall (c (a j)) 1)) :=
      hdisj hne'
    rw [interior_closedBall _ one_ne_zero, interior_closedBall _ one_ne_zero] at hd
    exact two_le_of_disjoint hd)
  have := ha i
  rw [mem_closedBall] at this
  linarith

/-- Open disks reduce to closed disks with disjoint interiors. -/
theorem notCoverableOpen_of_closed (h : NotCoverableClosed.{u}) : NotCoverableOpen.{u} := by
  intro ι c hdisj hcov
  refine h ι c (fun a b hab => ?_) (hcov.trans (Set.iUnion_mono fun a => ball_subset_closedBall))
  show Disjoint (interior (closedBall (c a) 1)) (interior (closedBall (c b) 1))
  rw [interior_closedBall _ one_ne_zero, interior_closedBall _ one_ne_zero]
  exact hdisj hab

/-- The source's finite families are a special case. -/
theorem not_coverable_of_open (h : NotCoverableOpen.{0}) : ¬ Coverable (Set.range P) := by
  rintro ⟨C, hdisj, hcov⟩
  refine h C (fun x => (x : E)) (fun a b hab => hdisj a.2 b.2 (fun e => hab (Subtype.ext e)))
    (fun p hp => ?_)
  obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.1 (hcov hp)
  exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hpx⟩

lemma coverable_mono {X Y : Set E} (hXY : X ⊆ Y) (h : Coverable Y) : Coverable X := by
  obtain ⟨C, h1, h2⟩ := h
  exact ⟨C, h1, hXY.trans h2⟩

/-- σ ≤ 41. -/
theorem sigma_of_open (h : ¬ Coverable (Set.range P)) : SigmaAtMost41 := by
  intro n hn
  by_contra hlt
  push Not at hlt
  classical
  let s : Finset E := Finset.univ.image P
  have hs : s.card ≤ n := by
    calc s.card ≤ (Finset.univ : Finset (Fin 42)).card := Finset.card_image_le
      _ = 42 := by simp
      _ ≤ n := hlt
  obtain ⟨t, hst, htc⟩ := Infinite.exists_superset_card_eq s n hs
  refine h (coverable_mono ?_ (hn t htc))
  rintro _ ⟨i, rfl⟩
  exact hst (Finset.mem_image_of_mem P (Finset.mem_univ i))

/-- σ ≤ 41, supremum form. -/
theorem sigmaSSup_of_sigma (h : SigmaAtMost41) : SigmaSSupAtMost41 :=
  csSup_le' fun n hn => h n hn

/-! ## Positive control -/

/-- Explicit centres in thousandths: three disks cover all points but the last. -/
noncomputable def ctrl (k : Fin 3) : E :=
  !₂[((![12, -1832, 1990] k : ℤ) : ℝ) / 1000, ((![-183, 592, 116] k : ℤ) : ℝ) / 1000]

/-- Which control disk covers each point. -/
def grp : Fin 42 → Fin 3 := ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

lemma ctrl_sep (k l : Fin 3) (h : k ≠ l) : 2 ≤ dist (ctrl k) (ctrl l) := by
  have hsq : 4 ≤ dist (ctrl k) (ctrl l) ^ 2 := by
    rw [dist_sq_E]
    fin_cases k <;> fin_cases l <;> simp_all [ctrl] <;> norm_num
  nlinarith [dist_nonneg (x := ctrl k) (y := ctrl l)]

lemma ctrl_cover (i : Fin 42) (hi : i ≠ 41) : dist (P i) (ctrl (grp i)) < 1 := by
  have hsq : dist (P i) (ctrl (grp i)) ^ 2 < 1 := by
    rw [dist_sq_E, (P_apply i).1, (P_apply i).2]
    fin_cases i <;> simp_all [ctrl, grp, pts] <;> norm_num
  nlinarith [dist_nonneg (x := P i) (y := ctrl (grp i))]

theorem positiveControl : PositiveControl := by
  classical
  refine ⟨Finset.univ.image ctrl, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨l, rfl⟩ := hy
    exact ball_disjoint_ball (by
      have := ctrl_sep k l (fun e => hxy (by rw [e]))
      linarith)
  · rintro _ ⟨⟨i, rfl⟩, hi⟩
    have hi' : i ≠ 41 := fun e => hi (by rw [e]; rfl)
    refine Set.mem_iUnion₂.2 ⟨ctrl (grp i), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [mem_ball]
    exact ctrl_cover i hi'

end DiskCover
