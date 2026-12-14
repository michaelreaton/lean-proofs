import Pentagulation.PentagulationSixCoverPath

/-!
# Two interior vertices have at most two common rim neighbours

A common rim neighbour orders its two spokes. No other common neighbour
can give the same order, since those four spokes would alternate. This
uses the existing separation theorem directly, without enumerating words.
-/

namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk Hand Hand.Geo
open scoped Classical
open Finset

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  {K : Disk V D F} {a : D} {u v : V}

private theorem ordered_eq (ha : K.face a = none) {s t s' t' : D}
    (hs : IsSpoke K s) (ht : IsSpoke K t) (hs' : IsSpoke K s') (ht' : IsSpoke K t')
    (h : K.tail s = K.tail t) (h' : K.tail s' = K.tail t')
    (hu : K.tail (K.reverse s) = K.tail (K.reverse s'))
    (hv : K.tail (K.reverse t) = K.tail (K.reverse t'))
    (hne : K.tail (K.reverse t) ≠ K.tail (K.reverse s))
    (hl : key K a s < key K a t) (hr : key K a s' < key K a t') :
    K.tail s = K.tail s' := by
  have imp {i j k l : D}
      (hi : IsSpoke K i) (hj : IsSpoke K j) (hk : IsSpoke K k) (hl : IsSpoke K l)
      (a₁ : key K a i < key K a j) (a₂ : key K a j < key K a k)
      (a₃ : key K a k < key K a l) (e : K.tail (K.reverse i) = K.tail (K.reverse k))
      (f : K.tail (K.reverse j) = K.tail (K.reverse l))
      (g : K.tail (K.reverse j) ≠ K.tail (K.reverse i)) : False := by
    apply sep_geo ha hi hk hj hl (lt_trans a₁ a₂) ⟨a₁,a₂⟩ (Or.inr a₃)
      (Or.inl e) g (by rwa [← e]) (by rwa [← f]) (by rwa [← f, ← e])
    rw [f]
  have he : rpos K a t = rpos K a s :=
    rpos_eq a ha (rpos_spec a ha hs.1).1 ((rpos_spec a ha hs.1).2.trans h)
  have he' : rpos K a t' = rpos K a s' :=
    rpos_eq a ha (rpos_spec a ha hs'.1).1 ((rpos_spec a ha hs'.1).2.trans h')
  rcases lt_trichotomy (rpos K a s) (rpos K a s') with hx | hx | hx
  · exact (imp hs ht hs' ht' hl ((key_lt_iff a ha ht.1 hs'.1).mpr
      (Or.inl (he.symm ▸ hx))) hr hu hv hne).elim
  · exact (rpos_spec a ha hs.1).2.symm.trans (by rw [hx]; exact (rpos_spec a ha hs'.1).2)
  · exact (imp hs' ht' hs ht hr ((key_lt_iff a ha ht'.1 hs.1).mpr
      (Or.inl (he'.symm ▸ hx))) hl hu.symm hv.symm (by rwa [← hv, ← hu])).elim

theorem mem_spokesAt {x : V} {d : D} : d ∈ spokesAt' K x ↔
    K.tail d = x ∧ ¬K.OnBoundary (K.tail (K.reverse d)) := by simp [spokesAt']

variable [DecidableEq V] [DecidableEq D] [DecidableEq F]

noncomputable def nbr (K : Disk V D F) (x : V) : Finset V :=
  (univ.filter fun d => K.tail d = x).image (fun d => K.tail (K.reverse d))

omit [DecidableEq D] [DecidableEq F] in
theorem mem_nbr : v ∈ nbr K u ↔ ∃ d, K.tail d = u ∧ K.tail (K.reverse d) = v := by
  simp [nbr]

omit [DecidableEq D] [DecidableEq F] in
theorem nbr_symm : v ∈ nbr K u ↔ u ∈ nbr K v := by
  have one (u v : V) (h : v ∈ nbr K u) : u ∈ nbr K v := by
    obtain ⟨d, rfl, rfl⟩ := mem_nbr.mp h
    exact mem_nbr.mpr ⟨K.reverse d, rfl, congrArg K.tail (K.reverse_involutive d)⟩
  exact ⟨one _ _, one _ _⟩

omit [DecidableEq D] [DecidableEq F] in
theorem not_mem_nbr : u ∉ nbr K u := by
  intro h
  obtain ⟨d, h₁, h₂⟩ := mem_nbr.mp h
  exact K.endpoints_ne d (h₁.trans h₂.symm)

omit [DecidableEq D] [DecidableEq F] in
theorem nbr_card (K : Disk V D F) (x : V) : (nbr K x).card = K.degree x :=
  card_image_of_injOn (fun _ ha _ hb e => K.unique_dart
    (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e))

noncomputable def rimNbr (K : Disk V D F) (x : V) : Finset V := nbr K x ∩ K.boundaryVertices

omit [DecidableEq D] in
theorem mem_rimNbr {x : V} : x ∈ rimNbr K u ↔ K.OnBoundary x ∧
    ∃ d, K.tail d = x ∧ K.tail (K.reverse d) = u := by
  rw [rimNbr, mem_inter, K.mem_boundaryVertices, nbr_symm, mem_nbr, and_comm]

omit [DecidableEq D] in
theorem common_le_two (hu : ¬ K.OnBoundary u) (hv : ¬ K.OnBoundary v) (hne : u ≠ v) :
    (rimNbr K u ∩ rimNbr K v).card ≤ 2 := by
  let X := rimNbr K u ∩ rimNbr K v
  obtain ⟨a, ha⟩ := K.outer_nonempty
  have ex (x : ↥X) : ∃ s t, IsSpoke K s ∧ IsSpoke K t ∧ K.tail s = x.val ∧ K.tail t = x.val ∧
      K.tail (K.reverse s) = u ∧ K.tail (K.reverse t) = v := by
    obtain ⟨h₁, h₂⟩ := mem_inter.mp x.property
    obtain ⟨hx, s, hs, es⟩ := mem_rimNbr.mp h₁
    obtain ⟨_, t, ht, et⟩ := mem_rimNbr.mp h₂
    exact ⟨s,t,⟨hs.symm ▸ hx, es.symm ▸ hu⟩,⟨ht.symm ▸ hx, et.symm ▸ hv⟩,hs,ht,es,et⟩
  choose s t h using ex
  let f (x : ↥X) := decide (key K a (s x) < key K a (t x))
  have hneq (x : ↥X) : key K a (s x) ≠ key K a (t x) := by
    obtain ⟨hs, ht, _, _, es, et⟩ := h x
    intro e
    exact hne (es.symm.trans ((congrArg (K.tail ∘ K.reverse)
      (key_injective a ha hs.1 ht.1 e)).trans et))
  have hi : Function.Injective f := by
    intro x y hxy
    obtain ⟨hs, ht, sx, tx, es, et⟩ := h x
    obtain ⟨hs', ht', sy, ty, es', et'⟩ := h y
    have he : key K a (s x) < key K a (t x) ↔ key K a (s y) < key K a (t y) := by
      simpa [f] using hxy
    apply Subtype.ext
    rcases lt_or_gt_of_ne (hneq x) with hx | hx
    · exact sx.symm.trans ((ordered_eq ha hs ht hs' ht' (sx.trans tx.symm) (sy.trans ty.symm)
        (es.trans es'.symm) (et.trans et'.symm) (by rwa [es, et, ne_comm]) hx (he.mp hx)).trans sy)
    · have hy := lt_of_le_of_ne (le_of_not_gt (mt he.mpr hx.not_gt)) (hneq y).symm
      exact tx.symm.trans ((ordered_eq ha ht hs ht' hs' (tx.trans sx.symm) (ty.trans sy.symm)
        (et.trans et'.symm) (es.trans es'.symm) (by rwa [es, et]) hx hy).trans ty)
  simpa only [Fintype.card_coe, Fintype.card_bool] using Fintype.card_le_of_injective f hi

omit [DecidableEq D] in
theorem rimNbr_lower (hr : K.Regular) (hu : ¬K.OnBoundary u) :
    6 ≤ (rimNbr K u).card + K.interiorVertices.card := by
  have hs : nbr K u ⊆ rimNbr K u ∪ K.interiorVertices.erase u := by
    intro x hx
    by_cases hb : K.OnBoundary x
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, (K.mem_boundaryVertices _).mpr hb⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨fun he => not_mem_nbr (he ▸ hx),
        (K.mem_interiorVertices _).mpr hb⟩)
  have hi := (K.mem_interiorVertices _).mpr hu
  have h := (card_le_card hs).trans (card_union_le _ _)
  rw [nbr_card, hr.1 u hu, card_erase_of_mem hi] at h
  have := card_pos.mpr (show K.interiorVertices.Nonempty from ⟨_, hi⟩)
  omega

omit [DecidableEq D] in
theorem inward_count (K : Disk V D F) (x : V) :
    (spokesAt' K x).card = (nbr K x ∩ K.interiorVertices).card := by
  refine card_bij (fun d _ => K.tail (K.reverse d)) ?_ ?_ ?_
  · intro d hd
    obtain ⟨ht, he⟩ := mem_spokesAt.mp hd
    exact mem_inter.mpr ⟨mem_nbr.mpr ⟨d, ht, rfl⟩, (K.mem_interiorVertices _).mpr he⟩
  · intro d hd e he eq
    exact K.unique_dart (Prod.ext
      ((mem_spokesAt.mp hd).1.trans (mem_spokesAt.mp he).1.symm) eq)
  · intro y hy
    obtain ⟨h, hi⟩ := mem_inter.mp hy
    obtain ⟨d, hd, rfl⟩ := mem_nbr.mp h
    exact ⟨d, mem_spokesAt.mpr ⟨hd, (K.mem_interiorVertices _).mp hi⟩, rfl⟩

omit [DecidableEq D] in
theorem rim_degree (hlen : 3 ≤ K.boundaryLength) (hc : Chordless K)
    {x : V} (hx : K.OnBoundary x) :
    K.degree x = (nbr K x ∩ K.interiorVertices).card + 2 := by
  have hu := degree_le_spokesAt hc hx
  rw [inward_count] at hu
  refine le_antisymm hu ?_
  obtain ⟨d, rfl, hd⟩ := hx
  obtain ⟨a, rfl⟩ := K.next.surjective d
  have ha := (K.face_next a).symm.trans hd
  let X := nbr K (K.tail (K.next a)) ∩ K.interiorVertices
  have h₀ : K.tail a ≠ K.tail (K.next (K.next a)) := by
    intro h
    have he := K.boundary_tail_inj a ha (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, by omega⟩) h
    exact (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val he)
  have h₁ : K.tail a ∉ X := fun h => (K.mem_interiorVertices _).mp (mem_inter.mp h).2
    ⟨a, rfl, ha⟩
  have h₂ : K.tail (K.next (K.next a)) ∉ X := fun h =>
    (K.mem_interiorVertices _).mp (mem_inter.mp h).2 ⟨_, rfl, (K.face_next _).trans hd⟩
  have hsub : insert (K.tail a) (insert (K.tail (K.next (K.next a))) X) ⊆
      nbr K (K.tail (K.next a)) := by
    apply insert_subset
    · exact nbr_symm.mpr (mem_nbr.mpr ⟨a, rfl, (K.facial_step a).symm⟩)
    · exact insert_subset (mem_nbr.mpr ⟨K.next a, rfl, (K.facial_step _).symm⟩)
        inter_subset_left
  have h := card_le_card hsub
  rw [card_insert_of_notMem (by simp [h₀,h₁]), card_insert_of_notMem h₂, nbr_card] at h
  exact h

end Pentagulation.Six.Cover
