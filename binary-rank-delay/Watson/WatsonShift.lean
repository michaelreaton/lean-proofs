import Watson.WatsonLayer

/-!
# Omitting rectangles by shifting the parity check

The set D can be any family of words having constant parity on each
product of edges. Such a family need not have the same parity on two
different products. The shift depends only on the column, so the pieces
are still rectangles.
-/
namespace Watson.Edges
open Fintype
open scoped Classical
variable {V C : Type} {k : ℕ} (G : Edges V C)

lemma count_layer [Fintype V] [DecidableEq V] [Nonempty V] (l : ℕ) :
    (l + 1) * card V ^ l ≤ card {r : Fin (l+1) → Option V // single r} := by
  classical
  let erase (i : Fin (l+1)) (v : Fin (l+1) → V) (j : Fin (l+1)) :=
    if j = i then none else some (v j)
  have spec (i : Fin (l+1)) (v : Fin (l+1) → V) : single (erase i v) := by
    refine ⟨i, by simp [erase], ?_⟩
    intro j hj
    by_contra h
    simp [erase,h] at hj
  let f : Fin (l+1) × (Fin (l+1) → V) → {r // single (k := l+1) (V := V) r} × V :=
    fun p => (⟨erase p.1 p.2, spec p.1 p.2⟩, p.2 p.1)
  have hf : Function.Injective f := by
    rintro ⟨i,v⟩ ⟨j,w⟩ h
    have he : erase i v = erase j w := congrArg (fun x => x.1.val) h
    have hv : v i = w j := congrArg Prod.snd h
    have hij : i = j := by
      by_contra hn
      have := congrFun he i
      simp [erase, hn] at this
    subst j
    have hvw : v = w := by
      funext a
      by_cases ha : a = i
      · exact ha.symm ▸ hv
      · simpa [erase, ha] using congrFun he a
    rw [hvw]
  have hc := card_le_of_injective f hf
  rw [card_prod, card_prod, card_fun, card_fin, pow_succ, ← mul_assoc] at hc
  exact Nat.le_of_mul_le_mul_right hc card_pos

variable [DecidableEq V]

private lemma avoid (D : Set (Fin k → V))
    (hD : ∀ e u v, u ∈ D → v ∈ D → G.meets u e → G.meets v e →
      G.parity e u = G.parity e v) (e : Fin k → C) :
    ∃ b : ZMod 2, ∀ v, G.meets v e → G.parity e v = b → v ∉ D := by
  by_cases h : ∃ u ∈ D, G.meets u e
  · obtain ⟨u,hu,hm⟩ := h
    refine ⟨G.parity e u + 1, fun v hv hp hd => ?_⟩
    have bad := (hD e u v hu hd hm hv).trans hp
    exact one_ne_zero (add_left_cancel (show G.parity e u + 1 = G.parity e u + 0 by
      rw [add_zero]; exact bad.symm))
  · exact ⟨0, fun v hv _ hd => h ⟨v, hd, hv⟩⟩

/-- Partition using singleton rows off the one-erasure layer and one
rectangle for each remaining word on that layer. -/
theorem shifted [Fintype V] (D : Set (Fin k → V)) [Fintype D]
    (hD : ∀ e u v, u ∈ D → v ∈ D → G.meets u e → G.meets v e →
      G.parity e u = G.parity e v) :
    HasBound (power G.inc k)
      (((card V + 1)^k - card {r : Fin k → Option V // single r}) +
        (card V ^ k - card D)) := by
  classical
  choose b hb using G.avoid D hD
  let A := {r : Fin k → Option V // ¬single r}
  let B := {v : Fin k → V // v ∉ D}
  let rows : A ⊕ B → (Fin k → Option V) → Prop :=
    Sum.elim (fun x r => x.val = r) (fun v r => single r ∧ agrees r v.val)
  let cols : A ⊕ B → (Fin k → C) → Prop :=
    Sum.elim (fun x e => power G.inc k x.val e)
      (fun v e => G.meets v.val e ∧ G.parity e v.val = b e)
  refine ⟨A ⊕ B, inferInstance, rows, cols, ?_, ?_, ?_⟩
  · rw [card_sum]
    change card {r : Fin k → Option V // ¬ single r} +
      card {v : Fin k → V // v ∉ D} ≤ _
    rw [card_subtype_compl single, card_subtype_compl (fun v => v ∈ D),
      card_fun, card_fun, card_fin, card_option]
  · rintro (x|v) r e hr hc
    · exact (show x.val = r from hr) ▸ (show power G.inc k x.val e from hc)
    · change single r ∧ agrees r v.val at hr
      change G.meets v.val e ∧ _ at hc
      intro i
      rcases hr.2 i with hi | hi
      · exact Or.inl hi
      · unfold inc
        rw [hi]
        exact Or.inr ((hc.1 i).imp (congrArg some) (congrArg some))
  · intro r e he
    by_cases h : single r
    · obtain ⟨v, ⟨hv,hm,hp⟩, hu⟩ := G.unique_word r e h he (b e)
      refine ⟨Sum.inr ⟨v, hb e v hm hp⟩, ⟨⟨h,hv⟩,hm,hp⟩, ?_⟩
      rintro (x|w) ⟨hr,hc⟩
      · exact (x.property ((show x.val = r from hr).symm ▸ h)).elim
      · exact congrArg Sum.inr (Subtype.ext (hu w.val ⟨(show single r ∧ agrees r w.val from hr).2, hc⟩))
    · refine ⟨Sum.inl ⟨r,h⟩, ⟨rfl,he⟩, ?_⟩
      rintro (x|w) ⟨hr,hc⟩
      · exact congrArg Sum.inl (Subtype.ext (show x.val = r from hr))
      · exact (h (show single r ∧ agrees r w.val from hr).1).elim

end Watson.Edges
