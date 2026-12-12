import UnilluminableRooms.UnilluminableRoomsAssemblyCert

/-!
# Graphs of assemblies: from the local certificate to the whole construction

For a square-free finite `U ⊆ ℤ²`, the tile set `build π U`

* has exactly two boundary edges at every point of its boundary (`build_degree`);
* satisfies the corner condition (`build_corner`);
* has as interior A-points exactly the points `4u`, `u ∈ U` (`build_source`);
* has as flat points exactly the midpoints `4u + 2 d4 j` of the grid edges (`build_flat`).
-/

namespace UnilluminableRooms
namespace Assembly

/-- The grid position of the cell of `p`. -/
def gOf (p : Pt) : Pt := (p.1 / 4, p.2 / 4)

/-- The residue of `p`. -/
def rOf (p : Pt) : Pt := (p.1 % 4, p.2 % 4)

theorem pz (x : Pt) : ((0 : ℤ), (0 : ℤ)) + x = x := by
  obtain ⟨a, b⟩ := x; simp

theorem decomp (p : Pt) : p = rOf p + sc 4 (gOf p) := by
  obtain ⟨x, y⟩ := p
  simp only [rOf, gOf, sc, Prod.mk_add_mk, Prod.mk.injEq]
  omega

theorem rOf_mem (p : Pt) : rOf p ∈ residues := by
  have h1 : 0 ≤ p.1 % 4 := by omega
  have h2 : p.1 % 4 < 4 := by omega
  have h3 : 0 ≤ p.2 % 4 := by omega
  have h4 : p.2 % 4 < 4 := by omega
  unfold rOf
  generalize p.1 % 4 = a at *
  generalize p.2 % 4 = b at *
  interval_cases a <;> interval_cases b <;> decide

theorem mem_rng {z u : ℤ} (hz0 : 0 ≤ z) (hz3 : z ≤ 3) (h1 : z - 4 ≤ 4 * u) (h2 : 4 * u ≤ z + 4) :
    u ∈ rng z := by
  unfold rng
  split_ifs with h
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

theorem mem_windowL {r u : Pt} (hr : r ∈ residues) (h1 : r.1 - 4 ≤ 4 * u.1)
    (h2 : 4 * u.1 ≤ r.1 + 4) (h3 : r.2 - 4 ≤ 4 * u.2) (h4 : 4 * u.2 ≤ r.2 + 4) :
    u ∈ windowL r := by
  have hb : 0 ≤ r.1 ∧ r.1 ≤ 3 ∧ 0 ≤ r.2 ∧ r.2 ≤ 3 := by
    unfold residues at hr
    simp only [List.mem_flatMap, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    obtain ⟨a, ha, b, hb, rfl⟩ := hr
    omega
  unfold windowL
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨u.1, mem_rng hb.1 hb.2.1 h1 h2, u.2, mem_rng hb.2.2.1 hb.2.2.2 h3 h4, rfl⟩

theorem cert_at {r : Pt} (hr : r ∈ residues) (π : Bool) {S : List Pt}
    (hS : S ∈ (windowL r).sublists) (hsq : sqFreeL S = true) :
    localOK π (fun u => S.contains u) r = true := by
  have := cert_ok
  unfold cert at this
  simp only [List.all_eq_true] at this
  have h := this r hr π (by cases π <;> simp) S hS
  simpa [hsq] using h

section Transfer

variable (π : Bool) (U : Finset Pt)

/-- The occupancy of `U`. -/
def occOf (U : Finset Pt) : Pt → Bool := fun x => decide (x ∈ U)

/-- The local window set at `p`. -/
def winSet (U : Finset Pt) (p : Pt) : List Pt :=
  (windowL (rOf p)).filter fun v => decide (v + gOf p ∈ U)

theorem winSet_contains {p v : Pt} (hv : v ∈ windowL (rOf p)) :
    (winSet U p).contains v = decide (v + gOf p ∈ U) := by
  unfold winSet
  by_cases h : v + gOf p ∈ U
  · simp [h, List.mem_filter, hv]
  · simp [h, List.mem_filter]

theorem winSet_sqFree (hU : SquareFree U) (p : Pt) : sqFreeL (winSet U p) = true := by
  unfold sqFreeL
  rw [List.all_eq_true]
  intro g hg
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
  by_contra hc
  simp only [not_or, Bool.not_eq_false] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  unfold winSet at hg h1 h2 h3
  simp only [List.contains_iff_mem, List.mem_filter, decide_eq_true_eq] at hg h1 h2 h3
  apply hU (g + gOf p)
  refine ⟨hg.2, ?_, ?_, ?_⟩
  · simpa [add_right_comm] using h1.2
  · simpa [add_right_comm] using h2.2
  · simpa [add_right_comm] using h3.2

/-- The tiles at `p` are decided by the local window. -/
theorem memTest_window (p : Pt) (t : Tile) (ht : rOf p ∈ t.verts) :
    memTest π (occOf U) (shT t (sc 4 (gOf p))) =
      memTest (piSh π (gOf p)) (fun u => (winSet U p).contains u) t := by
  rw [memTest_shift]
  apply memTest_local
  intro u hu
  obtain ⟨n1, n2⟩ := near_cv ht
  rw [abs_le] at n1 n2
  unfold Win at hu
  rw [winSet_contains U (mem_windowL (rOf_mem p) (by omega) (by omega) (by omega) (by omega))]
  rfl

theorem decide_mem_build (t : Tile) :
    decide (t ∈ build π U) = memTest π (occOf U) t := by
  by_cases h : t ∈ build π U
  · rw [decide_eq_true h]; exact ((mem_build π U t).1 h).symm
  · rw [decide_eq_false h]; symm; rw [Bool.eq_false_iff]; intro h'
    exact h ((mem_build π U t).2 h')

theorem bitsP_eq (p : Pt) (hp : (p.1 + p.2) % 2 = 0) (k : Fin 8) :
    bitsP (build π U) p k = lbP (piSh π (gOf p)) (fun u => (winSet U p).contains u) (rOf p) k := by
  have hr : ((rOf p).1 + (rOf p).2) % 2 = 0 := by simp only [rOf]; omega
  have h1 : secP p k = shT (secP (rOf p) k) (sc 4 (gOf p)) := by rw [← secP_add, ← decomp]
  unfold bitsP lbP
  rw [decide_mem_build, h1, memTest_window π U p _ ((mem_secP hr k _).2 (Or.inl rfl))]

theorem bitsC_eq (p : Pt) (hp : (p.1 + p.2) % 2 = 1) (k : Fin 4) :
    bitsC (build π U) p k = lbC (piSh π (gOf p)) (fun u => (winSet U p).contains u) (rOf p) k := by
  have hr : ((rOf p).1 + (rOf p).2) % 2 = 1 := by simp only [rOf]; omega
  have h1 : secC p k = shT (secC (rOf p) k) (sc 4 (gOf p)) := by rw [← secC_add, ← decomp]
  unfold bitsC lbC
  rw [decide_mem_build, h1, memTest_window π U p _ ((mem_secC hr k _).2 (Or.inl rfl))]

theorem localOK_at (hU : SquareFree U) (p : Pt) :
    localOK (piSh π (gOf p)) (fun u => (winSet U p).contains u) (rOf p) = true :=
  cert_at (rOf_mem p) _ (List.mem_sublists.2 (List.filter_sublist)) (winSet_sqFree U hU p)

end Transfer

/-! ### The global properties -/

variable {π : Bool} {U : Finset Pt}

theorem ncard_ne_zero_of_bdry {R : Finset Tile} {p q : Pt} (h : IsBdryEdge R p q) :
    {x | IsBdryEdge R p x}.ncard ≠ 0 := by
  have hp := bdry_step h
  rcases Int.emod_two_eq_zero_or_one (p.1 + p.2) with hs | hs
  · rw [bdryNbrs_P R hs]
    apply Set.ncard_ne_zero_of_mem (a := q)
    · obtain ⟨k, rfl⟩ := step_P hs hp
      exact ⟨k, (bdry_P R hs k).1 h, rfl⟩
  · rw [bdryNbrs_C R hs]
    apply Set.ncard_ne_zero_of_mem (a := q)
    · obtain ⟨k, rfl⟩ := step_C hs hp
      exact ⟨k, (bdry_C R hs k).1 h, rfl⟩

theorem build_degree (hU : SquareFree U) (p : Pt) (h : ∃ q, IsBdryEdge (build π U) p q) :
    {q | IsBdryEdge (build π U) p q}.ncard = 2 := by
  obtain ⟨q, hq⟩ := h
  have hne := ncard_ne_zero_of_bdry hq
  have hok := localOK_at π U hU p
  unfold localOK at hok
  rcases Int.emod_two_eq_zero_or_one (p.1 + p.2) with hs | hs
  · have hr : ((rOf p).1 + (rOf p).2) % 2 = 0 := by simp only [rOf]; omega
    simp only [hr, ↓reduceIte] at hok
    rw [ncard_bdry_P _ hs] at hne ⊢
    have : bitsP (build π U) p = lbP (piSh π (gOf p)) (fun u => (winSet U p).contains u) (rOf p) :=
      funext (bitsP_eq π U p hs)
    rw [this] at hne ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    omega
  · have hr : ¬ ((rOf p).1 + (rOf p).2) % 2 = 0 := by simp only [rOf]; omega
    simp only [hr, ↓reduceIte] at hok
    rw [ncard_bdry_C _ hs] at hne ⊢
    have : bitsC (build π U) p = lbC (piSh π (gOf p)) (fun u => (winSet U p).contains u) (rOf p) :=
      funext (bitsC_eq π U p hs)
    rw [this] at hne ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    omega

theorem build_corner (hU : SquareFree U) : CornerCondition (build π U) := by
  intro p hA hin
  have hok := localOK_at π U hU p
  unfold localOK at hok
  rw [isA_iff] at hA
  rcases Int.emod_two_eq_zero_or_one (p.1 + p.2) with hs | hs
  · have hr : ((rOf p).1 + (rOf p).2) % 2 = 0 := by simp only [rOf]; omega
    have hr1 : ¬ (rOf p).1 % 2 = 0 := by simp only [rOf]; omega
    simp only [hr, hr1, ↓reduceIte] at hok
    rw [corner_P _ hs]
    rw [inRoom_P _ hs] at hin
    have : bitsP (build π U) p = lbP (piSh π (gOf p)) (fun u => (winSet U p).contains u) (rOf p) :=
      funext (bitsP_eq π U p hs)
    rw [this] at hin ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
    rcases hok.2 with h | h
    · exfalso
      obtain ⟨k, hk⟩ := hin
      rw [List.any_eq_false] at h
      exact absurd hk (by simpa using h k (List.mem_finRange k))
    · exact h
  · have hr : ¬ ((rOf p).1 + (rOf p).2) % 2 = 0 := by simp only [rOf]; omega
    simp only [hr, ↓reduceIte] at hok
    rw [corner_C _ hs]
    rw [inRoom_C _ hs] at hin
    have : bitsC (build π U) p = lbC (piSh π (gOf p)) (fun u => (winSet U p).contains u) (rOf p) :=
      funext (bitsC_eq π U p hs)
    rw [this] at hin ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
    rcases hok.2 with h | h
    · exfalso
      obtain ⟨k, hk⟩ := hin
      rw [List.any_eq_false] at h
      exact absurd hk (by simpa using h k (List.mem_finRange k))
    · exact h

theorem window_00 (p : Pt) (hA : IsAPoint p) : ((0 : ℤ), (0 : ℤ)) ∈ windowL (rOf p) := by
  rw [isA_iff] at hA
  apply mem_windowL (rOf_mem p) <;> simp only [rOf] <;> omega

theorem build_source (hU : SquareFree U) (p : Pt) :
    IsSource (build π U) p ↔ ∃ u ∈ U, p = sc 4 u := by
  unfold IsSource
  constructor
  · rintro ⟨hA, hint⟩
    have hA' := hA
    rw [isA_iff] at hA'
    have hs : (p.1 + p.2) % 2 = 0 := by omega
    have hok := localOK_at π U hU p
    unfold localOK at hok
    have hr : ((rOf p).1 + (rOf p).2) % 2 = 0 := by simp only [rOf]; omega
    have hr1 : (rOf p).1 % 2 = 0 := by simp only [rOf]; omega
    simp only [hr, hr1, ↓reduceIte] at hok
    rw [interior_P _ hs] at hint
    have : bitsP (build π U) p = lbP (piSh π (gOf p)) (fun u => (winSet U p).contains u) (rOf p) :=
      funext (bitsP_eq π U p hs)
    rw [this] at hint
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hall : (List.finRange 8).all (lbP (piSh π (gOf p)) (fun u => (winSet U p).contains u)
        (rOf p)) = true := by
      rw [List.all_eq_true]; intro k _; exact hint k
    rw [hok.2.1, Bool.and_eq_true, beq_iff_eq] at hall
    obtain ⟨h0, h00⟩ := hall
    rw [winSet_contains U (window_00 p hA)] at h00
    refine ⟨gOf p, by simpa [pz] using h00, ?_⟩
    conv_lhs => rw [decomp p, h0]
    simp
  · rintro ⟨u, hu, rfl⟩
    have hA : IsAPoint (sc 4 u) := by rw [isA_iff]; simp only [sc]; omega
    refine ⟨hA, ?_⟩
    intro t ht
    rw [mem_build]
    obtain ⟨m, rfl⟩ := (mem_verts_P (sc4_even u) t).1 ht
    obtain ⟨j, hj, hk⟩ := secP0_info m
    have h1 : secP (sc 4 u) m = shT (secP 0 m) (sc 4 u) := by rw [← secP_add]; simp
    unfold memTest memCK
    rw [h1, cv_sh _ (sc4_even u), sk_sh _ (sc4_even u), hj, add_comm, owner_core]
    simp only [coreTest, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    refine ⟨by simpa [occOf] using hu, ?_⟩
    rcases hk with h | h <;> simp [h]

theorem build_flat (hU : SquareFree U) (p : Pt) :
    IsFlat (build π U) p ↔ ∃ u ∈ U, ∃ j : Fin 4, (j = 0 ∨ j = 1) ∧ u + d4 j ∈ U ∧
      p = sc 4 u + sc 2 (d4 j) := by
  by_cases hA : IsAPoint p
  · have hA' := hA
    rw [isA_iff] at hA'
    have hs : (p.1 + p.2) % 2 = 0 := by omega
    have hok := localOK_at π U hU p
    unfold localOK at hok
    have hr : ((rOf p).1 + (rOf p).2) % 2 = 0 := by simp only [rOf]; omega
    have hr1 : (rOf p).1 % 2 = 0 := by simp only [rOf]; omega
    simp only [hr, hr1, ↓reduceIte] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hflat := hok.2.2
    have hbits : bitsP (build π U) p =
        lbP (piSh π (gOf p)) (fun u => (winSet U p).contains u) (rOf p) :=
      funext (bitsP_eq π U p hs)
    have hF : IsFlat (build π U) p ↔
        (ntrP (bitsP (build π U) p) != 0 && !cornerP (bitsP (build π U) p)) = true := by
      unfold IsFlat
      rw [corner_P _ hs]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
      constructor
      · rintro ⟨⟨q, hq⟩, hc⟩
        refine ⟨?_, by simpa using hc⟩
        rw [← ncard_bdry_P _ hs]; exact ncard_ne_zero_of_bdry hq
      · rintro ⟨h0, hc⟩
        refine ⟨?_, by simp [hc]⟩
        rw [← ncard_bdry_P _ hs] at h0
        obtain ⟨q, hq⟩ := Set.nonempty_of_ncard_ne_zero h0
        exact ⟨q, hq⟩
    rw [hF, hbits, hflat]
    unfold flatSpec
    have hw10 : ((1 : ℤ), (0 : ℤ)) ∈ windowL (rOf p) → (winSet U p).contains (1, 0) =
        decide ((1, 0) + gOf p ∈ U) := winSet_contains U
    have hw01 : ((0 : ℤ), (1 : ℤ)) ∈ windowL (rOf p) → (winSet U p).contains (0, 1) =
        decide ((0, 1) + gOf p ∈ U) := winSet_contains U
    beta_reduce
    rw [winSet_contains U (window_00 p hA)]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro (⟨⟨h20, hu⟩, hv⟩ | ⟨⟨h02, hu⟩, hv⟩)
      · have hw : ((1 : ℤ), (0 : ℤ)) ∈ windowL (rOf p) := by
          apply mem_windowL (rOf_mem p) <;> rw [h20] <;> norm_num
        rw [hw10 hw] at hv
        refine ⟨gOf p, by simpa [pz] using hu, 0, Or.inl rfl, ?_, ?_⟩
        · simpa [d4, add_comm] using hv
        · conv_lhs => rw [decomp p, h20]
          simp [d4, sc, add_comm]
      · have hw : ((0 : ℤ), (1 : ℤ)) ∈ windowL (rOf p) := by
          apply mem_windowL (rOf_mem p) <;> rw [h02] <;> norm_num
        rw [hw01 hw] at hv
        refine ⟨gOf p, by simpa [pz] using hu, 1, Or.inr rfl, ?_, ?_⟩
        · simpa [d4, add_comm] using hv
        · conv_lhs => rw [decomp p, h02]
          simp [d4, sc, add_comm]
    · rintro ⟨u, hu, j, hj, hv, rfl⟩
      obtain ⟨x, y⟩ := u
      rcases hj with rfl | rfl
      · left
        have hg : gOf (sc 4 (x, y) + sc 2 (d4 0)) = (x, y) := by
          simp [gOf, sc, d4] <;> omega
        have hr' : rOf (sc 4 (x, y) + sc 2 (d4 0)) = (2, 0) := by
          simp [rOf, sc, d4] <;> omega
        have hw : ((1 : ℤ), (0 : ℤ)) ∈ windowL (rOf (sc 4 (x, y) + sc 2 (d4 0))) := by
          rw [hr']; try decide
        rw [hw10 hw, hg, hr']
        simp only [true_and]
        exact ⟨by simpa [pz] using hu, by simpa [d4, add_comm] using hv⟩
      · right
        have hg : gOf (sc 4 (x, y) + sc 2 (d4 1)) = (x, y) := by
          simp [gOf, sc, d4] <;> omega
        have hr' : rOf (sc 4 (x, y) + sc 2 (d4 1)) = (0, 2) := by
          simp [rOf, sc, d4] <;> omega
        have hw : ((0 : ℤ), (1 : ℤ)) ∈ windowL (rOf (sc 4 (x, y) + sc 2 (d4 1))) := by
          rw [hr']; try decide
        rw [hw01 hw, hg, hr']
        simp only [true_and]
        exact ⟨by simpa [pz] using hu, by simpa [d4, add_comm] using hv⟩
  · constructor
    · rintro ⟨⟨q, hq⟩, hc⟩
      exfalso
      apply hc
      apply build_corner hU p hA
      obtain ⟨_, t, ⟨ht, h1, _⟩, _⟩ := hq
      exact ⟨t, ht, h1⟩
    · rintro ⟨u, -, j, hj, -, rfl⟩
      exfalso; apply hA
      rw [isA_iff]
      obtain ⟨x, y⟩ := u
      rcases hj with rfl | rfl <;> simp [sc, d4] <;> omega

end Assembly
end UnilluminableRooms
