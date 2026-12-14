import Pentagulation.PentagulationLowerDiskProfile

/-!
# Corners of a chordless disk

A *corner* is a dart out of a boundary vertex whose two neighbours on the
dart's face are interior. In a chordless disk every dart out of a boundary
vertex `r` is a corner except at most three, so there are at least
`Σ (deg r - 3)` corners. A corner on a triangle turns into a dart between two
interior vertices (the third side of the triangle), and a face of size `k`
holds at most `k / 2` corners, so at most `2 d` corners lie on faces of size
at least four. Counting the darts out of interior vertices then gives
`3 n ≤ 30 + 12 d` for a disk with boundary degrees four or five: this is the
bound `n ≤ 10 + 4 d`, obtained here without counting components
of the interior graph.
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F)

/-- Boundary vertices of a given degree. -/
def boundaryOfDegree (k : ℕ) : Finset V :=
  K.boundaryVertices.filter fun v => K.degree v = k

omit [DecidableEq D] in
theorem boundaryLength_eq_four_add_five
    (hdeg : ∀ v, K.OnBoundary v → K.degree v = 4 ∨ K.degree v = 5) :
    K.boundaryLength = (K.boundaryOfDegree 4).card + (K.boundaryOfDegree 5).card ∧
      ∑ v ∈ K.boundaryVertices, K.degree v =
        4 * (K.boundaryOfDegree 4).card + 5 * (K.boundaryOfDegree 5).card := by
  have hfive : K.boundaryVertices.filter (fun v => ¬ K.degree v = 4) = K.boundaryOfDegree 5 := by
    ext v
    simp only [boundaryOfDegree, Finset.mem_filter, mem_boundaryVertices]
    constructor
    · rintro ⟨hv, h4⟩
      exact ⟨hv, (hdeg v hv).resolve_left h4⟩
    · rintro ⟨hv, h5⟩
      exact ⟨hv, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [← K.card_boundaryVertices, boundaryOfDegree, ← hfive]
    exact (Finset.card_filter_add_card_filter_not _).symm
  · rw [← Finset.sum_filter_add_sum_filter_not K.boundaryVertices (fun v => K.degree v = 4), hfive]
    have h4 : ∑ v ∈ K.boundaryOfDegree 4, K.degree v = (K.boundaryOfDegree 4).card * 4 :=
      Finset.sum_const_nat fun v hv => (Finset.mem_filter.mp hv).2
    have h5 : ∑ v ∈ K.boundaryOfDegree 5, K.degree v = (K.boundaryOfDegree 5).card * 5 :=
      Finset.sum_const_nat fun v hv => (Finset.mem_filter.mp hv).2
    rw [← boundaryOfDegree, h4, h5]
    ring

/-- A dart out of a boundary vertex whose face neighbours are both interior. -/
def Corner (e : D) : Prop :=
  K.OnBoundary (K.tail e) ∧ ¬ K.OnBoundary (K.tail (K.reverse e)) ∧
    ¬ K.OnBoundary (K.tail (K.next.symm e))

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem tail_next_symm_reverse (e : D) :
    K.tail (K.reverse (K.next.symm e)) = K.tail e := by
  rw [← K.facial_step, Equiv.apply_symm_apply]

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem reverse_reverse (d : D) : K.reverse (K.reverse d) = d := K.reverse_involutive d

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
/-- In a chordless disk the only darts from a boundary vertex `r` to a
boundary vertex are the outer dart `a` out of `r` and the reverse of the outer
dart into `r`. -/
theorem boundary_head_cases (hchord : K.TagSafe fun v => decide (K.OnBoundary v))
    {a e : D} (ha : K.face a = none) (he : K.tail e = K.tail a)
    (hb : K.OnBoundary (K.tail (K.reverse e))) :
    e = a ∨ e = K.reverse (K.next.symm a) := by
  have hra : K.OnBoundary (K.tail a) := ⟨a, rfl, ha⟩
  rcases hchord e (by simpa [he] using hra) (by simpa using hb) with h | h
  · exact Or.inl (K.face_simple e a (h.trans ha.symm) he)
  · right
    have hx : K.next (K.reverse e) = a := by
      apply K.face_simple
      · rw [K.face_next, h, ha]
      · rw [K.facial_step, K.reverse_reverse, he]
    rw [← hx, Equiv.symm_apply_apply, K.reverse_reverse]

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem tail_reverse_next_symm (a : D) :
    K.tail (K.reverse (K.next.symm a)) = K.tail a := K.tail_next_symm_reverse a

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
/-- Every dart out of a boundary vertex is a corner, except the outer dart `a`,
the reverse of the outer dart into the vertex, and the rotation successor of `a`. -/
theorem corner_of_ne (hchord : K.TagSafe fun v => decide (K.OnBoundary v))
    {a e : D} (ha : K.face a = none) (he : K.tail e = K.tail a)
    (h₁ : e ≠ a) (h₂ : e ≠ K.reverse (K.next.symm a)) (h₃ : e ≠ K.next (K.reverse a)) :
    K.Corner e := by
  refine ⟨he ▸ ⟨a, rfl, ha⟩, fun hb => ?_, fun hb => ?_⟩
  · rcases K.boundary_head_cases hchord ha he hb with h | h
    · exact h₁ h
    · exact h₂ h
  · -- the rotation predecessor of `e` also leaves the boundary vertex
    set q := K.next.symm e
    have hq : K.tail (K.reverse q) = K.tail a := (K.tail_next_symm_reverse e).trans he
    have hqb : K.OnBoundary (K.tail (K.reverse (K.reverse q))) := by rwa [K.reverse_reverse]
    rcases K.boundary_head_cases hchord ha hq hqb with h | h
    · apply h₃
      rw [← h, K.reverse_reverse, Equiv.apply_symm_apply]
    · apply h₁
      have hq' : q = K.next.symm a := by
        have := congrArg K.reverse h
        rwa [K.reverse_reverse, K.reverse_reverse] at this
      calc e = K.next q := (Equiv.apply_symm_apply _ _).symm
        _ = a := by rw [hq', Equiv.apply_symm_apply]

omit [DecidableEq D] [DecidableEq F] in
/-- Darts whose tail lies in a set of vertices, counted by degrees. -/
theorem card_tail_mem (S : Finset V) :
    (Finset.univ.filter fun d => K.tail d ∈ S).card = ∑ v ∈ S, K.degree v := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun d => K.tail d ∈ S)
    (t := S) (f := K.tail) (by intro d hd; simpa using hd)
  rw [h]
  refine Finset.sum_congr rfl fun v hv => ?_
  unfold degree
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨h ▸ hv, h⟩

omit [DecidableEq F] in
/-- At least `deg r - 3` corners leave each boundary vertex `r`. -/
theorem degree_le_corners_add_three (hchord : K.TagSafe fun v => decide (K.OnBoundary v))
    {r : V} (hr : K.OnBoundary r) :
    K.degree r ≤ (Finset.univ.filter fun e => K.Corner e ∧ K.tail e = r).card + 3 := by
  obtain ⟨a, hat, ha⟩ := hr
  have hsub : (Finset.univ.filter fun e => K.tail e = r) ⊆
      (Finset.univ.filter fun e => K.Corner e ∧ K.tail e = r) ∪
        {a, K.reverse (K.next.symm a), K.next (K.reverse a)} := by
    intro e he
    have he' : K.tail e = K.tail a := (Finset.mem_filter.mp he).2.trans hat.symm
    by_cases h₁ : e = a
    · simp [h₁]
    by_cases h₂ : e = K.reverse (K.next.symm a)
    · simp [h₂]
    by_cases h₃ : e = K.next (K.reverse a)
    · simp [h₃]
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, K.corner_of_ne hchord ha he' h₁ h₂ h₃, (Finset.mem_filter.mp he).2⟩)
  calc K.degree r ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left Finset.card_le_three _

omit [DecidableEq F] in
/-- At least `deg r - 2` darts go from each boundary vertex `r` into the interior. -/
theorem degree_le_inward_add_two (hchord : K.TagSafe fun v => decide (K.OnBoundary v))
    {r : V} (hr : K.OnBoundary r) :
    K.degree r ≤ (Finset.univ.filter fun e =>
      K.tail e = r ∧ ¬ K.OnBoundary (K.tail (K.reverse e))).card + 2 := by
  obtain ⟨a, hat, ha⟩ := hr
  have hsub : (Finset.univ.filter fun e => K.tail e = r) ⊆
      (Finset.univ.filter fun e => K.tail e = r ∧ ¬ K.OnBoundary (K.tail (K.reverse e))) ∪
        {a, K.reverse (K.next.symm a)} := by
    intro e he
    have he₀ := (Finset.mem_filter.mp he).2
    by_cases hb : K.OnBoundary (K.tail (K.reverse e))
    · rcases K.boundary_head_cases hchord ha (he₀.trans hat.symm) hb with h | h <;> simp [h]
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀, hb⟩)
  calc K.degree r ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left Finset.card_le_two _

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
/-- A corner lies on a bounded face. -/
theorem Corner.face_ne_none {e : D} (h : K.Corner e) : K.face e ≠ none := by
  intro hf
  apply h.2.1
  refine ⟨K.next e, K.facial_step e, ?_⟩
  rw [K.face_next, hf]

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
/-- The successor of a corner on its face is not a corner. -/
theorem Corner.next_not {e : D} (h : K.Corner e) : ¬ K.Corner (K.next e) := by
  intro h'
  apply h.2.1
  rw [← K.facial_step]
  exact h'.1

omit [DecidableEq V] in
/-- A face of size `k` holds at most `k / 2` corners. -/
theorem two_mul_corners_le_size (f : F) :
    2 * (Finset.univ.filter fun e => K.Corner e ∧ K.face e = some f).card ≤ K.size f := by
  let C := Finset.univ.filter fun e => K.Corner e ∧ K.face e = some f
  let N := Finset.univ.filter fun e => ¬ K.Corner e ∧ K.face e = some f
  have hCN : C.card ≤ N.card := by
    refine Finset.card_le_card_of_injOn K.next ?_ K.next.injective.injOn
    intro e he
    obtain ⟨hc, hf⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.next_not, (K.face_next e).trans hf⟩
  have hsplit : C.card + N.card = K.size f := by
    unfold size
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [C, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · exact Finset.disjoint_filter.mpr fun e _ h h' => h'.1 h.1
  change 2 * C.card ≤ K.size f
  omega

omit [DecidableEq V] [DecidableEq D] in
/-- On a triangle, a corner turns into a dart between two interior vertices. -/
theorem Corner.next_interior {e : D} (h : K.Corner e) {f : F} (hf : K.face e = some f)
    (h3 : K.size f = 3) :
    ¬ K.OnBoundary (K.tail (K.next e)) ∧ ¬ K.OnBoundary (K.tail (K.reverse (K.next e))) := by
  have hmem : e ∈ K.faceDarts (some f) := (K.mem_faceDarts _ _).mpr hf
  have hcyc := (K.face_isCycleOn (some f)).pow_card_apply hmem
  have hcard : (K.faceDarts (some f)).card = 3 := h3
  rw [hcard] at hcyc
  have hnn : K.next (K.next e) = K.next.symm e := by
    apply K.next.injective
    rw [Equiv.apply_symm_apply]
    simpa [pow_succ, Equiv.Perm.mul_apply] using hcyc
  refine ⟨?_, ?_⟩
  · rw [K.facial_step]
    exact h.2.1
  · rw [← K.facial_step, hnn]
    exact h.2.2

omit [DecidableEq D] in
/-- Darts out of interior vertices. -/
theorem card_tail_interior (hreg : K.Regular) :
    (Finset.univ.filter fun d => ¬ K.OnBoundary (K.tail d)).card = 5 * K.interiorVertices.card := by
  have h := K.card_tail_mem K.interiorVertices
  simp only [mem_interiorVertices] at h
  rw [h, Finset.sum_const_nat fun v hv => hreg.1 v ((K.mem_interiorVertices v).mp hv), mul_comm]

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem card_in_out_eq :
    (Finset.univ.filter fun d => ¬ K.OnBoundary (K.tail d) ∧ K.OnBoundary (K.tail (K.reverse d))).card =
      (Finset.univ.filter fun d => K.OnBoundary (K.tail d) ∧
        ¬ K.OnBoundary (K.tail (K.reverse d))).card := by
  refine Finset.card_bij' (fun d _ => K.reverse d) (fun d _ => K.reverse d) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, K.reverse_reverse] at hd ⊢
    exact ⟨hd.2, hd.1⟩
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, K.reverse_reverse] at hd ⊢
    exact ⟨hd.2, hd.1⟩
  · intro d _; exact K.reverse_reverse d
  · intro d _; exact K.reverse_reverse d

/-- **Corner count.** In a chordless disk with interior degrees five and
boundary degrees four or five, `3 n ≤ 30 + 12 d`, where `n` counts the
boundary vertices of degree four and `d` is the surplus. -/
theorem three_mul_card_four_le (hreg : K.Regular)
    (hdeg : ∀ v, K.OnBoundary v → K.degree v = 4 ∨ K.degree v = 5)
    (hchord : K.TagSafe fun v => decide (K.OnBoundary v)) :
    3 * (K.boundaryOfDegree 4).card ≤ 30 + 12 * K.surplus := by
  obtain ⟨hm, hsum⟩ := K.boundaryLength_eq_four_add_five hdeg
  have hE := K.euler_interior_add_four_mul_boundary hreg
  have hB := K.card_boundaryVertices
  -- corners and inward darts, summed over the boundary
  let corners := Finset.univ.filter fun e => K.Corner e
  have hcorner : ∑ r ∈ K.boundaryVertices, K.degree r ≤ corners.card + 3 * K.boundaryLength := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := corners) (t := K.boundaryVertices)
      (f := K.tail) (by intro e he; simpa using (Finset.mem_filter.mp he).2.1)
    rw [hfib, ← hB, Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r hr => ?_
    have h := K.degree_le_corners_add_three hchord ((K.mem_boundaryVertices r).mp hr)
    have he : (corners.filter fun e => K.tail e = r) =
        Finset.univ.filter fun e => K.Corner e ∧ K.tail e = r := by
      ext e; simp [corners]
    rw [he]
    omega
  let inward := Finset.univ.filter fun e => K.OnBoundary (K.tail e) ∧
    ¬ K.OnBoundary (K.tail (K.reverse e))
  have hinward : ∑ r ∈ K.boundaryVertices, K.degree r ≤ inward.card + 2 * K.boundaryLength := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := inward) (t := K.boundaryVertices)
      (f := K.tail) (by intro e he; simpa using (Finset.mem_filter.mp he).2.1)
    rw [hfib, ← hB, Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' := (K.mem_boundaryVertices r).mp hr
    have h := K.degree_le_inward_add_two hchord hr'
    have he : (inward.filter fun e => K.tail e = r) =
        Finset.univ.filter fun e => K.tail e = r ∧ ¬ K.OnBoundary (K.tail (K.reverse e)) := by
      ext e
      simp only [inward, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => ⟨h.2, h.1.2⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨h₁ ▸ hr', h₂⟩, h₁⟩
    rw [he]
    omega
  -- corners on triangles give interior-interior darts; the others are few
  let inner := Finset.univ.filter fun d => ¬ K.OnBoundary (K.tail d) ∧
    ¬ K.OnBoundary (K.tail (K.reverse d))
  let good := corners.filter fun e => ∃ f, K.face e = some f ∧ K.size f = 3
  let bad := corners.filter fun e => ¬ ∃ f, K.face e = some f ∧ K.size f = 3
  have hgood : good.card ≤ inner.card := by
    refine Finset.card_le_card_of_injOn K.next ?_ K.next.injective.injOn
    intro e he
    obtain ⟨hc, f, hf, h3⟩ := Finset.mem_filter.mp he |>.imp_left (fun h => (Finset.mem_filter.mp h).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.next_interior K hf h3⟩
  have hbad : bad.card ≤ 2 * K.surplus := by
    have hsub : bad ⊆ (Finset.univ : Finset F).biUnion fun f =>
        Finset.univ.filter fun e => K.Corner e ∧ K.face e = some f ∧ K.size f ≠ 3 := by
      intro e he
      obtain ⟨he₁, hn3⟩ := Finset.mem_filter.mp he
      have hc := (Finset.mem_filter.mp he₁).2
      obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp (hc.face_ne_none K)
      exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hc, hf, fun h3 => hn3 ⟨f, hf, h3⟩⟩⟩
    calc bad.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ ∑ f, 2 * (K.size f - 3) := by
        refine Finset.sum_le_sum fun f _ => ?_
        by_cases h3 : K.size f = 3
        · simp [h3]
        · have h2 := K.two_mul_corners_le_size f
          have hge := hreg.2 f
          have hle : (Finset.univ.filter fun e => K.Corner e ∧ K.face e = some f ∧ K.size f ≠ 3) ⊆
              Finset.univ.filter fun e => K.Corner e ∧ K.face e = some f := by
            intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact ⟨he.1, he.2.1⟩
          have := Finset.card_le_card hle
          omega
      _ = 2 * K.surplus := by rw [surplus, Finset.mul_sum]
  have hsplit : corners.card = good.card + bad.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  -- darts out of interior vertices
  have hout := K.card_tail_interior hreg
  have hio := K.card_in_out_eq
  have hpart : (Finset.univ.filter fun d => ¬ K.OnBoundary (K.tail d)).card = inner.card +
      (Finset.univ.filter fun d => ¬ K.OnBoundary (K.tail d) ∧
        K.OnBoundary (K.tail (K.reverse d))).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext d
      simp only [inner, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · exact Finset.disjoint_filter.mpr fun d _ h h' => h.2 h'.2
  change _ = inward.card at hio
  omega

end Pentagulation.LowerBridge.Disk
