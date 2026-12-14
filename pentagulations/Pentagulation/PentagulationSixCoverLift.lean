import Pentagulation.PentagulationSixCoverOpen
import Pentagulation.PentagulationLowerDiskMirror

/-!
# An isomorphism of opened disks suffices

For minimum maps in the stated range the outer orbit is distinguished
by length. Thus no mark, root or degree labelling is required in the
hypothesis, in either orientation.
-/
namespace Pentagulation.Six.Cover

open LowerBridge
open scoped Classical

section
variable {V D F W E G : Type} [Fintype V] [Fintype D] [Fintype F]
  [Fintype W] [Fintype E] [Fintype G] {K : Disk V D F} {J : Disk W E G}

theorem Iso.tail_eq (e : Iso (frame K) (frame J)) {x y : D}
    (h : K.tail x = K.tail y) : J.tail (e.dart x) = J.tail (e.dart y) := by
  obtain ⟨k, rfl⟩ := K.vertex_orbit x y h
  clear h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.comp_apply]
    change _ = J.tail (e.dart ((frame K).step ((frame K).rev _)))
    rw [e.step, e.rev]
    exact ih.trans ((J.facial_step _).trans (congrArg J.tail (J.reverse_involutive _))).symm

theorem Iso.face_eq (e : Iso (frame K) (frame J)) {x y : D}
    (h : K.face x = K.face y) : J.face (e.dart x) = J.face (e.dart y) := by
  obtain ⟨k, rfl⟩ := K.face_orbit x y h
  clear h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change _ = J.face (e.dart ((frame K).step _))
    rw [e.step]
    exact ih.trans (J.face_next _).symm

theorem Iso.count {U Z : Type} [DecidableEq U] [DecidableEq Z]
    (e : D ≃ E) (u : D → U) (z : E → Z)
    (h : ∀ x y, u x = u y → z (e x) = z (e y))
    (k : ∀ x y, z x = z y → u (e.symm x) = u (e.symm y)) (x : D) :
    (Finset.univ.filter fun d => u d = u x).card =
    (Finset.univ.filter fun d => z d = z (e x)).card := by
  refine Finset.card_bij' (fun d _ => e d) (fun d _ => e.symm d) ?_ ?_
    (fun _ _ => e.symm_apply_apply _) (fun _ _ => e.apply_symm_apply _)
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h _ _ (Finset.mem_filter.mp hd).2⟩
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [Equiv.symm_apply_apply] using k _ _ (Finset.mem_filter.mp hd).2⟩

theorem Iso.degree_eq [DecidableEq V] [DecidableEq W] (e : Iso (frame K) (frame J)) (x : D) :
    K.degree (K.tail x) = J.degree (J.tail (e.dart x)) :=
  Iso.count e.dart K.tail J.tail (fun _ _ => e.tail_eq) (fun _ _ => (Sew.IsoInv e).tail_eq) x

theorem Iso.length_eq [DecidableEq F] [DecidableEq G] (e : Iso (frame K) (frame J)) (x : D) :
    (K.faceDarts (K.face x)).card = (J.faceDarts (J.face (e.dart x))).card :=
  Iso.count e.dart K.face J.face (fun _ _ => e.face_eq) (fun _ _ => (Sew.IsoInv e).face_eq) x

def Iso.reflect (e : Iso (frame K) (frame J).flip) : Iso (frame K) (frame J.mirror) where
  dart := e.dart.trans J.reverse
  rev x := congrArg J.reverse (e.rev x)
  step x := by
    change J.reverse (e.dart ((frame K).step x)) =
      J.reverse (J.next.symm (J.reverse (J.reverse (e.dart x))))
    rw [e.step, J.reverse_involutive]
    rfl

theorem mirror_length [DecidableEq G] (x : E) :
    (J.mirror.faceDarts (J.mirror.face (J.reverse x))).card =
      (J.faceDarts (J.face x)).card := by
  have h := Iso.count J.reverse J.mirror.face J.face (fun _ _ h => h)
    (fun a b h => by
      change J.face (J.reverse (J.reverse.symm a)) = J.face (J.reverse (J.reverse.symm b))
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]) (J.reverse x)
  rwa [J.reverse_involutive] at h

end

variable {n : ℕ}

noncomputable abbrev opened (A : PentMap n (n + 14)) (hn : 19 ≤ n) :=
  A.map.openedDisk A.threeConnected (by omega)

theorem long_face (A : PentMap n (n + 14)) (hn : 19 ≤ n)
    (x : (A.map.openedSide A.threeConnected (by omega)).Darts) :
    (opened A hn).face x = none ↔ 8 ≤ ((opened A hn).faceDarts ((opened A hn).face x)).card := by
  let K := opened A hn
  cases h : K.face x with
  | none =>
    have hb : n ≤ K.boundaryLength := by
      unfold K opened
      rw [A.map.opened_boundaryLength, A.map.card_rimPentagons A.threeConnected (by omega)]
      omega
    change none = none ↔ 8 ≤ K.boundaryLength
    exact iff_of_true rfl (by omega)
  | some f =>
    have hs := A.map.sum_dartDegree_sub_three A.threeConnected
    have hu := Finset.single_le_sum (f := fun u => A.map.dartDegree u - 3)
      (fun u _ => Nat.zero_le _) (Finset.mem_univ (A.map.openedFaceVertex (by omega) f.val))
    change some f = none ↔ 8 ≤ K.size f
    unfold K opened
    rw [A.map.openedDisk_size]
    exact iff_of_false (by simp) (by omega)

theorem opened_iso (A B : PentMap n (n + 14)) (hn : 19 ≤ n)
    (e : Iso (frame (opened A hn)) (frame (opened B hn))) : Isomorphic A B := by
  have gaps : ∀ x, (Fan.expansion A.map A.threeConnected (by omega)).gap x ↔
      (Fan.expansion B.map B.threeConnected (by omega)).gap (e.dart x) := by
    intro x
    rw [Fan.gap_iff, Fan.gap_iff, long_face A hn, long_face B hn, e.length_eq]
    apply and_congr_right
    intro _
    have h := e.degree_eq ((opened A hn).reverse x)
    change _ = (opened B hn).degree ((opened B hn).tail (e.dart ((frame (opened A hn)).rev x))) at h
    rw [e.rev] at h
    exact iff_of_eq (congrArg (· = 4) h)
  obtain ⟨u, _⟩ := Expansion.lift (Fan.sites A.map A.threeConnected (by omega))
    (Fan.sites B.map B.threeConnected (by omega)) e gaps
  exact ⟨⟨u.dart, u.rev, Or.inl u.step⟩⟩

theorem opened_flip_iso (A B : PentMap n (n + 14)) (hn : 19 ≤ n)
    (e : Iso (frame (opened A hn)) (frame (opened B hn)).flip) : Isomorphic A B := by
  let J := opened B hn
  have gaps : ∀ x, (Fan.expansion A.map A.threeConnected (by omega)).gap x ↔
      (Fan.expansion B.map B.threeConnected (by omega)).flip.gap (e.dart x) := by
    intro x
    change _ ↔ (Fan.expansion B.map B.threeConnected (by omega)).gap (J.next.symm (e.dart x))
    rw [Fan.gap_iff, Fan.gap_iff]
    have hf : J.face (J.next.symm (e.dart x)) = J.face (e.dart x) := by
      rw [← J.face_next (J.next.symm _), Equiv.apply_symm_apply]
    have ht : J.tail (J.reverse (J.next.symm (e.dart x))) = J.tail (e.dart x) := by
      rw [← J.facial_step, Equiv.apply_symm_apply]
    rw [hf, ht, long_face A hn, long_face B hn]
    have len := e.reflect.length_eq x
    change _ = (J.mirror.faceDarts (J.mirror.face (J.reverse (e.dart x)))).card at len
    rw [mirror_length] at len
    rw [len]
    apply and_congr_right
    intro _
    have h := e.reflect.degree_eq ((frame (opened A hn)).rev x)
    change _ = J.degree (J.tail (J.reverse (e.dart ((frame (opened A hn)).rev x)))) at h
    rw [e.rev] at h
    change _ = J.degree (J.tail (J.reverse (J.reverse (e.dart x)))) at h
    rw [J.reverse_involutive] at h
    exact iff_of_eq (congrArg (· = 4) h)
  obtain ⟨u, _⟩ := Expansion.lift (Fan.sites A.map A.threeConnected (by omega))
    (Fan.sites B.map B.threeConnected (by omega)).flip e gaps
  exact ⟨⟨u.dart, u.rev, Or.inr u.step⟩⟩

end Pentagulation.Six.Cover
