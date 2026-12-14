import Pentagulation.PentagulationStripCore

/-!
# Relabel a ribbon and its facial cycles as a sphere map
-/

namespace Pentagulation.Strip

open Function

namespace Ribbon

variable {V D : Type} (R : Ribbon V D)

theorem rotate_injective : Injective R.rotate := by
  intro x y he
  have ht : R.tail x = R.tail y :=
    (R.rotate_tail x).symm.trans ((congrArg R.tail he).trans (R.rotate_tail y))
  obtain ⟨m, hm⟩ := R.orbit (R.rotate x) x (R.rotate_tail _)
  obtain ⟨n, hn⟩ := R.orbit x y ht
  have hrot : (R.rotate^[n]) (R.rotate x) = R.rotate x := by
    rw [← iterate_succ_apply, iterate_succ_apply', hn, he]
  calc
    x = (R.rotate^[m]) (R.rotate x) := hm.symm
    _ = (R.rotate^[m]) ((R.rotate^[n]) (R.rotate x)) := congrArg _ hrot.symm
    _ = (R.rotate^[n]) ((R.rotate^[m]) (R.rotate x)) := by
      rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm m n]
    _ = y := by rw [hm, hn]

theorem step_injective : Injective R.step := R.rotate_injective.comp R.rev_rev.injective

end Ribbon

namespace Follows

variable {D : Type} {next : D → D} {l : List D}

theorem rotate_append {l r : List D} (h : Follows next (l ++ r)) :
    Follows next (r ++ l) := by
  by_cases hl : l = []
  · simpa [hl] using h
  by_cases hr : r = []
  · simpa [hr] using h
  obtain ⟨hc₁, hc₂, hs⟩ := List.isChain_append.mp h.1
  have hh₁ : (l ++ r).head? = l.head? := List.head?_append_of_ne_nil l hl
  have hh₂ : (r ++ l).head? = r.head? := List.head?_append_of_ne_nil r hr
  have he₁ := List.getLast?_append_of_ne_nil l hr
  have he₂ := List.getLast?_append_of_ne_nil r hl
  refine ⟨List.isChain_append.mpr ⟨hc₂, hc₁, ?_⟩, ?_⟩
  · simp only [Option.mem_def]
    exact fun _ ha _ hb => h.2 _ _ (he₁.trans ha) (hh₁.trans hb)
  · intro a b ha hb
    exact hs a (he₂.symm.trans ha) b (hh₂.symm.trans hb)

theorem start_at (h : Follows next l) {a : D} (ha : a ∈ l) :
    ∃ r, (a :: r).Perm l ∧ Follows next (a :: r) := by
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem ha
  exact ⟨ys ++ xs, (List.perm_append_comm (l₁ := a :: ys) (l₂ := xs)), h.rotate_append⟩

theorem step_get (h : Follows next l) (i : Nat) (hi : i < l.length) :
    next l[i] = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  by_cases hs : i + 1 < l.length
  · simpa only [Nat.mod_eq_of_lt hs] using (List.isChain_iff_getElem.mp h.1 i hs)
  · have hlen : i + 1 = l.length := by omega
    have hlast : l.getLast? = some l[i] := by
      rw [List.getLast?_eq_getElem?]
      have hi' : l.length - 1 = i := by omega
      rw [hi', getElem?_pos l i hi]
    have hhead : l.head? = some (l[0]'(by omega)) := by
      rw [List.head?_eq_getElem?]
      exact getElem?_pos _ _ (by omega)
    simpa only [hlen, Nat.mod_self] using h.2 _ _ hlast hhead

end Follows

namespace Faces

variable {V D F : Type} {R : Ribbon V D}

def reindex {H : Type} (B : Faces R F) (e : H ≃ F) : Faces R H where
  word f := B.word (e f)
  follows f := B.follows (e f)
  simple f := B.simple (e f)
  cover d := by
    obtain ⟨f, hf, hu⟩ := B.cover d
    exact ⟨e.symm f, by simpa using hf, fun g hg => e.injective (by simpa using hu (e g) hg)⟩

/-- Changing the starting dart of each oriented cycle preserves the face book. -/
def permute (B : Faces R F) (word : F → List D)
    (perm : ∀ f, (word f).Perm (B.word f))
    (follows : ∀ f, Follows R.step (word f)) : Faces R F where
  word := word
  follows := follows
  simple f := ((perm f).map R.tail).nodup_iff.mpr (B.simple f)
  cover d := by
    simp_rw [(perm _).mem_iff]
    exact B.cover d

theorem tail_injective (B : Faces R F) (f : F) :
    Injective (fun i : Fin (B.word f).length => R.tail ((B.word f).get i)) := by
  intro i j h
  let w := (B.word f).map R.tail
  let k (a : Fin (B.word f).length) : Fin w.length := a.cast (List.length_map _).symm
  have hg : w.get (k i) = w.get (k j) := by
    simpa only [w, k, List.get_eq_getElem, List.getElem_map, Fin.val_cast] using h
  have hk : k i = k j := (List.nodup_iff_injective_get.mp (B.simple f)) hg
  exact Fin.ext (congrArg (fun j : Fin w.length => j.val) hk)

variable {n p : ℕ} (B : Faces R (Unit ⊕ Fin p))
variable (big : (B.word (.inl ())).length = n) (small : ∀ f, (B.word (.inr f)).length = 5)

private def dartIndex : Dart n p ≃ (Σ f, Fin (B.word f).length) :=
  let unit : Fin n ≃ Unit × Fin n :=
    { toFun := fun i => ((), i), invFun := Prod.snd
      left_inv := fun _ => rfl, right_inv := fun ⟨(), _⟩ => rfl }
  ((unit.sumCongr (Equiv.refl _)).trans
    (((Equiv.sigmaEquivProd _ _).symm.sumCongr (Equiv.sigmaEquivProd _ _).symm).trans
    ((Equiv.sumSigmaDistrib (fun f : Unit ⊕ Fin p => f.elim (fun _ => Fin n) (fun _ => Fin 5))).symm.trans
      (Equiv.sigmaCongrRight (fun
        | .inl u => finCongr (by cases u; exact big.symm)
        | .inr f => finCongr (small f).symm)))))

noncomputable def indexedDart : Dart n p ≃ D := (B.dartIndex big small).trans B.dartEquiv

private theorem indexed_left (i : Fin n) :
    B.indexedDart big small (.inl i) = (B.word (.inl ())).get (i.cast big.symm) := rfl

private theorem indexed_right (i : Fin p) (j : Fin 5) :
    B.indexedDart big small (.inr (i, j)) = (B.word (.inr i)).get (j.cast (small i).symm) := rfl

private theorem finRotate_mod {k : ℕ} (i : Fin k) : (finRotate k i).val = (i.val + 1) % k := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [coe_finRotate]
    split
    · rename_i h
      subst i
      simp
    · rename_i h
      rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last h))]

private theorem index_step (d : Dart n p) :
    B.indexedDart big small (faceNext n p d) = R.step (B.indexedDart big small d) := by
  rcases d with i | ⟨i,j⟩
  · change B.indexedDart big small (.inl (finRotate n i)) = _
    rw [B.indexed_left, B.indexed_left]
    symm
    simpa only [List.get_eq_getElem, Fin.val_cast, finRotate_mod, big] using
      (B.follows (.inl ())).step_get i.val (big.symm ▸ i.isLt)
  · change B.indexedDart big small (.inr (i, finRotate 5 j)) = _
    rw [B.indexed_right, B.indexed_right]
    symm
    simpa only [List.get_eq_getElem, Fin.val_cast, finRotate_mod, small i] using
      (B.follows (.inr i)).step_get j.val ((small i).symm ▸ j.isLt)

variable [Fintype V]

/-- Relabel the vertices and facial darts, with the Euler count supplied separately. -/
noncomputable def toSphere
    (euler : 2 * Fintype.card V + 2 * (p + 1) = n + 5 * p + 4) :
    SphereMap n p (Fintype.card V) := by
  classical
  let e := B.indexedDart big small
  let v := Fintype.equivFin V
  let rev := (e.trans (R.rev_rev.toPerm R.rev)).trans e.symm
  have er (d : Dart n p) : e (rev d) = R.rev (e d) := e.apply_symm_apply _
  refine {
    tail := v ∘ R.tail ∘ e
    reverse := rev
    reverse_involutive := fun d => e.injective (by rw [er, er, R.rev_rev])
    endpoints_ne := fun d h => R.loopless (e d) (by
      have hh := v.injective h
      change R.tail (e d) = R.tail (e (rev d)) at hh
      rwa [er] at hh)
    unique_dart := ?_
    tail_surjective := v.surjective.comp (R.tails.comp e.surjective)
    facial_step := ?_
    vertex_orbit := ?_
    boundary_simple := ?_
    pentagons_simple := ?_
    euler := euler }
  · intro d f h
    have h₁ := v.injective (congrArg Prod.fst h)
    have h₂ := v.injective (congrArg Prod.snd h)
    change R.tail (e (rev d)) = R.tail (e (rev f)) at h₂
    rw [er, er] at h₂
    exact e.injective (R.edges (Prod.ext h₁ h₂))
  · intro d
    change v (R.tail (e (faceNext n p d))) = v (R.tail (e (rev d)))
    rw [B.index_step big small, er, R.tail_step]
  · intro d f h
    have comm : Semiconj e (faceNext n p ∘ rev) R.rotate := by
      intro d
      show e (faceNext n p (rev d)) = R.rotate (e d)
      rw [B.index_step big small, er, R.step_rev]
    obtain ⟨k, hk⟩ := R.orbit (e d) (e f) (v.injective h)
    exact ⟨k, e.injective ((comm.iterate_right k d).trans hk)⟩
  · intro i j h
    have hv := v.injective h
    change R.tail (e (.inl i)) = R.tail (e (.inl j)) at hv
    rw [B.indexed_left, B.indexed_left] at hv
    apply Fin.cast_injective big.symm
    exact B.tail_injective (.inl ()) hv
  · intro f i j h
    have hv := v.injective h
    change R.tail (e (.inr (f,i))) = R.tail (e (.inr (f,j))) at hv
    rw [B.indexed_right, B.indexed_right] at hv
    apply Fin.cast_injective (small f).symm
    exact B.tail_injective (.inr f) hv

theorem toSphere_robust (euler : 2 * Fintype.card V + 2 * (p + 1) = n + 5 * p + 4)
    (h : Robust R.graph) : ThreeConnected (B.toSphere big small euler).graph := by
  let e := B.indexedDart big small
  let M := B.toSphere big small euler
  let v := Fintype.equivFin V
  have er (d : Dart n p) : e (M.reverse d) = R.rev (e d) := e.apply_symm_apply _
  let iso : R.graph ≃g M.graph :=
    { toEquiv := v
      map_rel_iff' := by
        intro x y
        change (∃ d, v (R.tail (e d)) = v x ∧ v (R.tail (e (M.reverse d))) = v y) ↔
          ∃ d, R.tail d = x ∧ R.tail (R.rev d) = y
        simp only [er, Equiv.apply_eq_iff_eq, e.surjective.exists] }
  simpa [Robust, ThreeConnected] using robust_iso iso h

end Faces
end Pentagulation.Strip
