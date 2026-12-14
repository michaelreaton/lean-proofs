import Pentagulation.PentagulationLowerBridge

/-!
# Counts in a combinatorial disk

The dart counts, boundary enumeration, and Euler identity used in Lemma E
of the pentagulation lower-bound argument.
-/

namespace Pentagulation.LowerBridge.Disk

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F)

def faceDarts (f : Option F) : Finset D :=
  Finset.univ.filter fun d => K.face d = f

omit [DecidableEq V] [DecidableEq D] in
@[simp] theorem mem_faceDarts (d : D) (f : Option F) :
    d ∈ K.faceDarts f ↔ K.face d = f := by simp [faceDarts]

def boundaryVertices : Finset V := (K.faceDarts none).image K.tail

def interiorVertices : Finset V := K.boundaryVerticesᶜ

omit [DecidableEq D] in
@[simp] theorem mem_boundaryVertices (v : V) :
    v ∈ K.boundaryVertices ↔ K.OnBoundary v := by
  simp only [boundaryVertices, Finset.mem_image, mem_faceDarts, OnBoundary, and_comm]

omit [DecidableEq D] in
@[simp] theorem mem_interiorVertices (v : V) :
    v ∈ K.interiorVertices ↔ ¬ K.OnBoundary v := by simp [interiorVertices]

omit [DecidableEq V] [DecidableEq D] in
theorem tail_injective_on_face (f : Option F) :
    Set.InjOn K.tail (K.faceDarts f : Set D) := by
  intro d hd e he h
  exact K.face_simple d e ((K.mem_faceDarts d f).mp hd |>.trans
    ((K.mem_faceDarts e f).mp he).symm) h

omit [DecidableEq D] in
@[simp] theorem card_boundaryVertices :
    K.boundaryVertices.card = K.boundaryLength :=
  Finset.card_image_of_injOn (K.tail_injective_on_face none)

omit [DecidableEq D] in
theorem card_interior_add_boundary :
    K.interiorVertices.card + K.boundaryLength = Fintype.card V := by
  rw [← K.card_boundaryVertices, interiorVertices, add_comm]
  exact Finset.card_add_card_compl _

omit [DecidableEq V] [DecidableEq D] in
theorem face_isCycleOn (f : Option F) :
    K.next.IsCycleOn (K.faceDarts f : Set D) := by
  refine ⟨⟨?_, K.next.injective.injOn, ?_⟩, ?_⟩
  · intro d hd
    apply (K.mem_faceDarts _ _).mpr
    rw [K.face_next]
    exact (K.mem_faceDarts _ _).mp hd
  · intro e he
    refine ⟨K.next.symm e, (K.mem_faceDarts _ _).mpr ?_, K.next.apply_symm_apply e⟩
    rw [← K.face_next (K.next.symm e), K.next.apply_symm_apply]
    exact (K.mem_faceDarts _ _).mp he
  · intro d hd e he
    obtain ⟨k, hk⟩ := K.face_orbit d e
      (((K.mem_faceDarts _ _).mp hd).trans ((K.mem_faceDarts _ _).mp he).symm)
    exact ⟨k, by simpa only [zpow_natCast, Equiv.Perm.coe_pow] using hk⟩

/-- The outer orbit, indexed starting from a specified outer dart. -/
noncomputable def boundaryDarts (d₀ : D) (h₀ : K.face d₀ = none) :
    Fin K.boundaryLength ≃ ↥(K.faceDarts none) := by
  have cyc := K.face_isCycleOn none
  have hd := (K.mem_faceDarts d₀ none).mpr h₀
  refine Equiv.ofBijective (fun i => ⟨(K.next ^ i.val) d₀, cyc.1.mapsTo.perm_pow _ hd⟩) ⟨?_, ?_⟩
  · intro i j h
    exact Fin.ext (cyc.injOn_pow_apply hd i.isLt j.isLt (congrArg Subtype.val h))
  · intro ⟨d, h⟩
    obtain ⟨i, hi, eq⟩ := cyc.exists_pow_eq hd h
    exact ⟨⟨i, hi⟩, Subtype.ext eq⟩

omit [DecidableEq V] [DecidableEq D] in
theorem boundaryDarts_apply (d₀ : D) (h₀ : K.face d₀ = none) (i : Fin K.boundaryLength) :
    (K.boundaryDarts d₀ h₀ i).val = (K.next^[i.val]) d₀ := by
  simp only [boundaryDarts, Equiv.ofBijective_apply, Equiv.Perm.coe_pow]

omit [DecidableEq V] [DecidableEq D] in
theorem boundaryLength_ge_two : 2 ≤ K.boundaryLength := by
  obtain ⟨d, hd⟩ := K.outer_nonempty
  have h₁ : d ∈ K.faceDarts none := (K.mem_faceDarts ..).mpr hd
  have h₂ : K.next d ∈ K.faceDarts none := (K.mem_faceDarts ..).mpr ((K.face_next d).trans hd)
  have hne : d ≠ K.next d := fun h => K.endpoints_ne d (by rw [← K.facial_step, ← h])
  exact Finset.one_lt_card.mpr ⟨d, h₁, K.next d, h₂, hne⟩

omit [DecidableEq D] [DecidableEq F] in
@[simp] theorem sum_degree : ∑ v, K.degree v = Fintype.card D := by
  simp only [degree, Finset.sum_card_fiberwise_eq_card_filter, Finset.mem_univ, Finset.filter_true,
    Finset.card_univ]

omit [DecidableEq V] [DecidableEq D] in
theorem sum_size_add_boundary :
    (∑ f, K.size f) + K.boundaryLength = Fintype.card D := by
  rw [add_comm]
  exact (Fintype.sum_option (fun f => (K.faceDarts f).card)).symm.trans (by
    simp only [faceDarts, Finset.sum_card_fiberwise_eq_card_filter, Finset.mem_univ,
      Finset.filter_true, Finset.card_univ])

omit [DecidableEq V] [DecidableEq D] in
theorem sum_size_eq (h : ∀ f, 3 ≤ K.size f) :
    ∑ f, K.size f = 3 * Fintype.card F + K.surplus := by
  have hsize (f : F) : K.size f = 3 + (K.size f - 3) := by have := h f; omega
  calc
    ∑ f, K.size f = ∑ f, (3 + (K.size f - 3)) := Finset.sum_congr rfl fun f _ => hsize f
    _ = 3 * Fintype.card F + K.surplus := by simp [surplus, Finset.sum_add_distrib, mul_comm]

omit [DecidableEq D] in
theorem sum_boundary_degree_add_interior (h : ∀ v, ¬ K.OnBoundary v → K.degree v = 5) :
    (∑ v ∈ K.boundaryVertices, K.degree v) + 5 * K.interiorVertices.card = Fintype.card D := by
  have hsum : ∑ v ∈ K.interiorVertices, K.degree v = 5 * K.interiorVertices.card := by
    rw [Finset.sum_const_nat (fun v hv => h v ((K.mem_interiorVertices v).mp hv)), mul_comm]
  rw [← hsum, interiorVertices, Finset.sum_add_sum_compl, K.sum_degree]

/-- The number of unoriented edges. -/
def edgeCount (_K : Disk V D F) : ℕ := Fintype.card D / 2

omit [DecidableEq V] [DecidableEq F] in
theorem card_darts_eq_two_mul_edgeCount : Fintype.card D = 2 * K.edgeCount := by
  let idx := Fintype.equivFin D
  let A := (Finset.univ : Finset D).filter fun d => idx d < idx (K.reverse d)
  have lt_iff (d : D) : d ∈ A ↔ idx d < idx (K.reverse d) := by simp [A]
  have hne (d : D) : idx (K.reverse d) ≠ idx d :=
    fun h => K.endpoints_ne d (congrArg K.tail (idx.injective h).symm)
  have hr (d : D) : K.reverse d ∈ Aᶜ ↔ d ∈ A := by
    rw [Finset.mem_compl, lt_iff, lt_iff, K.reverse_involutive d, not_lt]
    exact (le_iff_lt_or_eq).trans (or_iff_left (fun h => hne d h.symm))
  have hc : A.card = Aᶜ.card := Finset.card_bij'
    (fun d _ => K.reverse d) (fun d _ => K.reverse d) (fun d hd => (hr d).mpr hd)
    (fun d hd => (hr _).mp (by rwa [K.reverse_involutive d])) (fun d _ => K.reverse_involutive d)
    (fun d _ => K.reverse_involutive d)
  have hsum := Finset.card_add_card_compl A
  unfold edgeCount
  omega

/-- The edge-count form of Lemma E, with subtraction on the right. -/
theorem edgeCount_eq (h : ∀ f, 3 ≤ K.size f) :
    K.edgeCount = 3 * K.interiorVertices.card + 2 * K.boundaryLength - (3 + K.surplus) := by
  have he := K.euler
  have hc := K.card_darts_eq_two_mul_edgeCount
  have hv := K.card_interior_add_boundary
  have hs := K.sum_size_add_boundary
  rw [K.sum_size_eq h] at hs
  omega

omit [DecidableEq D] in
/-- Lemma E in the counting form used by the profile checker. -/
theorem euler_interior_add_four_mul_boundary (h : K.Regular) :
    K.interiorVertices.card + 4 * K.boundaryLength =
      6 + 2 * K.surplus + ∑ v ∈ K.boundaryVertices, K.degree v := by
  have he := K.euler
  have hv := K.card_interior_add_boundary
  have hs := K.sum_size_add_boundary
  have hd := K.sum_boundary_degree_add_interior h.1
  rw [K.sum_size_eq h.2] at hs
  omega

end Pentagulation.LowerBridge.Disk
