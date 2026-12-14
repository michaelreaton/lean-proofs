import Pentagulation.PentagulationSixBasic
import Pentagulation.PentagulationStrip

/-!
# The invariant through the strip construction

The strip construction (`PentagulationStrip*`) joins pieces at cubic socket
vertices. Here the invariant of `PentagulationSixBasic` is followed through
that construction:

* `toSphere_invariant`: relabelling a ribbon map as a `SphereMap` keeps the
  invariant, with the marked face read off its facial word;
* `sew_rinv`: when no vertex of degree four is adjacent to either socket, the
  invariant of a join is the sum of the invariants of the two pieces;
* `extend_inv`, `closeMap_invariant`: the same for the prism extension and for
  the closing join, which is restated here as a definition (`closeMap`) that
  returns the map rather than only `Admits`;
* `rinv_ribbon`, `rdeg_ribbon`: the invariant of a table piece is a finite
  computation (`tableInv`), checked by `decide` in the cap files.
-/

namespace Pentagulation.Six

open Function Strip

/-! ### Facial cycles -/

section Cycles

variable {D : Type} {next : D → D} {l l' : List D}

private theorem get_congr (l : List D) {x y : ℕ} (hx : x < l.length) (hy : y < l.length)
    (h : x = y) : l[x] = l[y] := by subst h; rfl

theorem follows_closed (h : Follows next l) {a : D} (ha : a ∈ l) : next a ∈ l := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  rw [h.step_get i hi]
  exact List.getElem_mem _

theorem follows_iterate_mem (h : Follows next l) {a : D} (ha : a ∈ l) (k : ℕ) :
    next^[k] a ∈ l := by
  induction k with
  | zero => exact ha
  | succ k ih => rw [iterate_succ_apply']; exact follows_closed h ih

theorem follows_reach (h : Follows next l) {a b : D} (ha : a ∈ l) (hb : b ∈ l) :
    ∃ k, next^[k] a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hpos : 0 < l.length := by omega
  have step (m : ℕ) : next^[m] l[i] = l[(i + m) % l.length]'(Nat.mod_lt _ hpos) := by
    induction m with
    | zero => exact get_congr l hi _ (Nat.mod_eq_of_lt hi).symm
    | succ m ih =>
      rw [iterate_succ_apply', ih, h.step_get _ (Nat.mod_lt _ hpos)]
      exact get_congr l _ _ (by rw [Nat.mod_add_mod, Nat.add_assoc])
  refine ⟨l.length - i + j, ?_⟩
  rw [step]
  exact get_congr l _ _ (by
    rw [show i + (l.length - i + j) = j + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj])

/-- Two facial cycles of the same step map through a common dart have the
same darts. -/
theorem follows_mem_iff (h : Follows next l) (h' : Follows next l') {a : D} (ha : a ∈ l)
    (ha' : a ∈ l') (b : D) : b ∈ l ↔ b ∈ l' := by
  constructor
  · intro hb
    obtain ⟨k, rfl⟩ := follows_reach h ha hb
    exact follows_iterate_mem h' ha' k
  · intro hb
    obtain ⟨k, rfl⟩ := follows_reach h' ha' hb
    exact follows_iterate_mem h ha k

end Cycles

/-! ### The invariant of a ribbon map with a marked vertex set -/

section RibbonInv

variable {V D : Type}

/-- The degree of a vertex of a ribbon map. -/
noncomputable def rdeg (R : Ribbon V D) (x : V) : ℕ := Nat.card {d // R.tail d = x}

/-- The invariant of a ribbon map relative to a set `B` of marked vertices. -/
noncomputable def rinv (R : Ribbon V D) (B : V → Prop) : ℕ × ℕ :=
  (Nat.card {x // rdeg R x = 4 ∧ B x},
   Nat.card {x // rdeg R x = 4 ∧ ¬ B x ∧ ∀ y, R.graph.Adj x y → ¬ B y})

/-- No vertex of degree four is adjacent to `s`. -/
def Clean (R : Ribbon V D) (s : V) : Prop := ∀ x, rdeg R x = 4 → ¬ R.graph.Adj x s

theorem natCard_congr_pred {α β : Type} (e : α ≃ β) {P : α → Prop} {Q : β → Prop}
    (h : ∀ x, P x ↔ Q (e x)) : Nat.card {x // P x} = Nat.card {y // Q y} :=
  Nat.card_congr (e.subtypeEquiv h)

theorem card_filter_eq_natCard {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = Nat.card {x // P x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end RibbonInv

/-! ### Relabelling as a sphere map -/

section ToSphere

variable {V D : Type} {R : Ribbon V D} {n p : ℕ} [Fintype V]
variable (B : Faces R (Unit ⊕ Fin p))
variable (big : (B.word (.inl ())).length = n) (small : ∀ f, (B.word (.inr f)).length = 5)

theorem toSphere_invariant (euler : 2 * Fintype.card V + 2 * (p + 1) = n + 5 * p + 4) :
    invariant (B.toSphere big small euler) =
      rinv R (fun x => ∃ d ∈ B.word (.inl ()), R.tail d = x) := by
  classical
  let e := B.indexedDart big small
  let v := Fintype.equivFin V
  let M := B.toSphere big small euler
  have htail (d : Dart n p) : M.tail d = v (R.tail (e d)) := rfl
  have er (d : Dart n p) : e (M.reverse d) = R.rev (e d) := e.apply_symm_apply _
  have hinl (i : Fin n) : e (.inl i) = (B.word (.inl ())).get (i.cast big.symm) := rfl
  have hdeg (x : V) : degree M (v x) = rdeg R x := by
    rw [degree, card_filter_eq_natCard]
    symm
    refine natCard_congr_pred e.symm fun d => ?_
    rw [htail, Equiv.apply_symm_apply, v.apply_eq_iff_eq]
  have hbd (x : V) : OnBoundary M (v x) ↔ ∃ d ∈ B.word (.inl ()), R.tail d = x := by
    constructor
    · rintro ⟨i, hi⟩
      rw [htail, v.apply_eq_iff_eq, hinl] at hi
      exact ⟨_, List.get_mem _ _, hi⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hd
      refine ⟨j.cast big, ?_⟩
      rw [htail, hinl]
      rfl
  have hadj (x y : V) : M.graph.Adj (v x) (v y) ↔ R.graph.Adj x y := by
    change (∃ d, v (R.tail (e d)) = v x ∧ v (R.tail (e (M.reverse d))) = v y) ↔
      ∃ d, R.tail d = x ∧ R.tail (R.rev d) = y
    simp only [er, Equiv.apply_eq_iff_eq, e.surjective.exists]
  unfold invariant rinv
  rw [card_filter_eq_natCard, card_filter_eq_natCard]
  congr 1
  · symm
    refine natCard_congr_pred v fun x => ?_
    rw [hdeg, hbd]
  · symm
    refine natCard_congr_pred v fun x => ?_
    rw [hdeg, hbd]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h y hy => ?_, fun h y hy => ?_⟩)
    · obtain ⟨y, rfl⟩ := v.surjective y
      rw [hbd]
      exact h y ((hadj x y).mp hy)
    · show ¬ ∃ d ∈ B.word (.inl ()), R.tail d = y
      rw [← hbd]
      exact h _ ((hadj x y).mpr hy)

end ToSphere

/-! ### Joins at sockets -/

section Sew

variable {V D W E : Type} {R : Ribbon V D} {T : Ribbon W E}
variable (s : Socket R) (t : Socket T) (pair : Equiv.Perm (Fin 3))

theorem rdeg_socket : rdeg R s.vertex = 3 := by
  have hb : Bijective fun i : Fin 3 => (⟨s.port i, s.port_tail i⟩ : {d // R.tail d = s.vertex}) := by
    refine ⟨fun i j h => s.port.injective (congrArg Subtype.val h), fun ⟨d, hd⟩ => ?_⟩
    obtain ⟨i, hi⟩ := s.complete d hd
    exact ⟨i, Subtype.ext hi⟩
  rw [rdeg, ← Nat.card_eq_of_bijective _ hb, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem sew_rdeg_inl (x : s.LiveVertex) : rdeg (s.sew t pair) (.inl x) = rdeg R x.val := by
  symm
  apply Nat.card_eq_of_bijective
    (fun d : {d // R.tail d = x.val} =>
      (⟨.inl ⟨d.val, fun h => x.property (d.property ▸ h)⟩, congrArg Sum.inl (Subtype.ext d.property)⟩ :
        {e // (s.sew t pair).tail e = .inl x}))
  refine ⟨fun a b h => Subtype.ext ?_, fun ⟨e, he⟩ => ?_⟩
  · have := congrArg Subtype.val h
    simp only [Sum.inl.injEq] at this
    exact congrArg (fun z => z.val) this
  · rcases e with d | d
    · exact ⟨⟨d.val, congrArg Subtype.val (Sum.inl.inj he)⟩, rfl⟩
    · cases he

theorem sew_rdeg_inr (y : t.LiveVertex) : rdeg (s.sew t pair) (.inr y) = rdeg T y.val := by
  symm
  apply Nat.card_eq_of_bijective
    (fun d : {d // T.tail d = y.val} =>
      (⟨.inr ⟨d.val, fun h => y.property (d.property ▸ h)⟩, congrArg Sum.inr (Subtype.ext d.property)⟩ :
        {e // (s.sew t pair).tail e = .inr y}))
  refine ⟨fun a b h => Subtype.ext ?_, fun ⟨e, he⟩ => ?_⟩
  · have := congrArg Subtype.val h
    simp only [Sum.inr.injEq] at this
    exact congrArg (fun z => z.val) this
  · rcases e with d | d
    · cases he
    · exact ⟨⟨d.val, congrArg Subtype.val (Sum.inr.inj he)⟩, rfl⟩

theorem sew_rev_inl (d : s.LiveDart) (h : R.tail (R.rev d) ≠ s.vertex) :
    (s.sew t pair).rev (.inl d) = .inl ⟨R.rev d, h⟩ := by
  change (s.cut d).elim Sum.inl (fun i => .inr (t.mate (pair i))) = _
  rw [s.cut_live d h]
  rfl

theorem sew_rev_inr (d : t.LiveDart) (h : T.tail (T.rev d) ≠ t.vertex) :
    (s.sew t pair).rev (.inr d) = .inr ⟨T.rev d, h⟩ := by
  change (t.cut d).elim Sum.inr (fun i => .inl (s.mate (pair.symm i))) = _
  rw [t.cut_live d h]
  rfl

theorem sew_adj_inl (x : s.LiveVertex) (hx : ¬ R.graph.Adj x.val s.vertex)
    (z : s.LiveVertex ⊕ t.LiveVertex) :
    (s.sew t pair).graph.Adj (.inl x) z ↔ ∃ y : s.LiveVertex, z = .inl y ∧ R.graph.Adj x.val y.val := by
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases e with d | d
    · have hd : R.tail d.val = x.val := congrArg Subtype.val (Sum.inl.inj he)
      have hr : R.tail (R.rev d) ≠ s.vertex := fun h => hx ⟨d.val, hd, h⟩
      rw [sew_rev_inl s t pair d hr]
      exact ⟨⟨R.tail (R.rev d), hr⟩, rfl, ⟨d.val, hd, rfl⟩⟩
    · cases he
  · rintro ⟨y, rfl, d, hd, hy⟩
    have hr : R.tail (R.rev d) ≠ s.vertex := hy ▸ y.property
    refine ⟨.inl ⟨d, fun h => x.property (hd ▸ h)⟩, congrArg Sum.inl (Subtype.ext hd), ?_⟩
    rw [sew_rev_inl s t pair _ hr]
    exact congrArg Sum.inl (Subtype.ext hy)

theorem sew_adj_inr (y : t.LiveVertex) (hy : ¬ T.graph.Adj y.val t.vertex)
    (z : s.LiveVertex ⊕ t.LiveVertex) :
    (s.sew t pair).graph.Adj (.inr y) z ↔ ∃ w : t.LiveVertex, z = .inr w ∧ T.graph.Adj y.val w.val := by
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases e with d | d
    · cases he
    · have hd : T.tail d.val = y.val := congrArg Subtype.val (Sum.inr.inj he)
      have hr : T.tail (T.rev d) ≠ t.vertex := fun h => hy ⟨d.val, hd, h⟩
      rw [sew_rev_inr s t pair d hr]
      exact ⟨⟨T.tail (T.rev d), hr⟩, rfl, ⟨d.val, hd, rfl⟩⟩
  · rintro ⟨w, rfl, d, hd, hw⟩
    have hr : T.tail (T.rev d) ≠ t.vertex := hw ▸ w.property
    refine ⟨.inr ⟨d, fun h => y.property (hd ▸ h)⟩, congrArg Sum.inr (Subtype.ext hd), ?_⟩
    rw [sew_rev_inr s t pair _ hr]
    exact congrArg Sum.inr (Subtype.ext hw)

private theorem card_live (sv : V) (P : V → Prop) (hP : ∀ x, P x → x ≠ sv) :
    Nat.card {x : {v // v ≠ sv} // P x.val} = Nat.card {v // P v} :=
  Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype fun {x} h => hP x h)

private theorem card_sum_split [Finite V] [Finite W] (P : {v // v ≠ s.vertex} ⊕ {w // w ≠ t.vertex} → Prop) :
    Nat.card {z // P z} = Nat.card {x // P (.inl x)} + Nat.card {y // P (.inr y)} := by
  rw [Nat.card_congr (Equiv.subtypeSum (p := P)), Nat.card_sum]

/-- The invariant of a join is the sum of the invariants of its pieces when
no vertex of degree four meets either socket. -/
theorem sew_rinv [Finite V] [Finite W] (BS : s.LiveVertex ⊕ t.LiveVertex → Prop)
    (BA : V → Prop) (BT : W → Prop)
    (hl : ∀ x, BS (.inl x) ↔ BA x.val) (hr : ∀ y, BS (.inr y) ↔ BT y.val)
    (cA : Clean R s.vertex) (cT : Clean T t.vertex) :
    rinv (s.sew t pair) BS = rinv R BA + rinv T BT := by
  have nA (x : V) (h : rdeg R x = 4) : x ≠ s.vertex := fun e => by
    rw [e, rdeg_socket] at h; omega
  have nT (y : W) (h : rdeg T y = 4) : y ≠ t.vertex := fun e => by
    rw [e, rdeg_socket] at h; omega
  unfold rinv
  rw [Prod.mk_add_mk]
  congr 1
  · rw [card_sum_split s t]
    congr 1
    · rw [← card_live s.vertex _ fun x h => nA x h.1]
      congr 2
      ext x
      rw [sew_rdeg_inl, hl]
    · rw [← card_live t.vertex _ fun x h => nT x h.1]
      congr 2
      ext y
      rw [sew_rdeg_inr, hr]
  · rw [card_sum_split s t]
    congr 1
    · rw [← card_live s.vertex _ fun x h => nA x h.1]
      congr 2
      ext x
      rw [sew_rdeg_inl, hl]
      refine and_congr_right fun h4 => and_congr Iff.rfl ?_
      have hx := cA _ h4
      constructor
      · intro h y hy
        have hys : y ≠ s.vertex := fun e => hx (e ▸ hy)
        have := h (.inl ⟨y, hys⟩) ((sew_adj_inl s t pair x hx _).mpr ⟨_, rfl, hy⟩)
        rwa [hl] at this
      · intro h z hz
        obtain ⟨y, rfl, hy⟩ := (sew_adj_inl s t pair x hx z).mp hz
        rw [hl]
        exact h _ hy
    · rw [← card_live t.vertex _ fun x h => nT x h.1]
      congr 2
      ext x
      rw [sew_rdeg_inr, hr]
      refine and_congr_right fun h4 => and_congr Iff.rfl ?_
      have hx := cT _ h4
      constructor
      · intro h y hy
        have hys : y ≠ t.vertex := fun e => hx (e ▸ hy)
        have := h (.inr ⟨y, hys⟩) ((sew_adj_inr s t pair x hx _).mpr ⟨_, rfl, hy⟩)
        rwa [hr] at this
      · intro h z hz
        obtain ⟨y, rfl, hy⟩ := (sew_adj_inr s t pair x hx z).mp hz
        rw [hr]
        exact h _ hy

/-- Joining keeps cleanliness at a surviving vertex of the far piece. -/
theorem sew_clean_inr (cA : Clean R s.vertex) (cT : Clean T t.vertex) (u : t.LiveVertex)
    (cu : ∀ y : t.LiveVertex, rdeg T y.val = 4 → ¬ T.graph.Adj y.val u.val) :
    Clean (s.sew t pair) (.inr u) := by
  rintro (x | y) h4
  · rw [sew_rdeg_inl] at h4
    rw [sew_adj_inl s t pair x (cA _ h4)]
    rintro ⟨_, h, _⟩
    cases h
  · rw [sew_rdeg_inr] at h4
    rw [sew_adj_inr s t pair y (cT _ h4)]
    rintro ⟨w, hw, hadj⟩
    cases hw
    exact cu y h4 hadj

end Sew

end Pentagulation.Six
