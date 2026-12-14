import Pentagulation.PentagulationHandSep
import Pentagulation.PentagulationHandWord
import Pentagulation.PentagulationHandSpokes

/-!
# The spoke word of a disk

List the spokes (darts from the rim into the interior) by their key: rim
position from a fixed outer dart, then decreasing rotation index at the rim
vertex. Their interior ends form a cyclic word. Together with interior
adjacency it is a `Word.SpokeWord`: its separation property is `sep_geo`.

A mid of the word (three equal consecutive labels) has its middle spoke alone
at its rim vertex. In a chordless disk that vertex has degree at most three.
Mids with different labels give two distinct rim vertices that are not the
ends of one rim edge.

This is the word form of Kabenyuk's argument, *Minimal pentagulations of
n-gons*, arXiv:2412.09161v1, §3 (Lemmas 3.4–3.10, Remark 3.9).
-/

namespace Pentagulation.Hand.Geo

open LowerBridge LowerBridge.Disk
open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]

/-! ### Residues in a window -/

theorem mod_window {n a x : ℕ} (hn : 0 < n) (h1 : a ≤ x) (h2 : x < a + n) :
    (x % n = x - a + a % n ∧ x - a + a % n < n) ∨
      (x % n + n = x - a + a % n ∧ n ≤ x - a + a % n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hr := Nat.mod_lt a hn
  have hk : k < n := by omega
  have e : (a + k) % n = (a % n + k) % n := by
    rw [Nat.add_mod a k n, Nat.add_mod (a % n) k n, Nat.mod_mod]
  rw [e, Nat.add_sub_cancel_left]
  by_cases hlt : a % n + k < n
  · left; rw [Nat.mod_eq_of_lt hlt]; omega
  · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem succ_mod_cases {n : ℕ} (hn : 0 < n) (x : ℕ) :
    (x + 1) % n = x % n + 1 ∨ ((x + 1) % n = 0 ∧ x % n + 1 = n) := by
  have := Nat.mod_lt x hn
  rcases Nat.lt_or_ge 1 n with h | h
  · rcases mod_window (a := x) (x := x + 1) hn (by omega) (by omega) with h' | h' <;> omega
  · have : n = 1 := by omega
    subst this; simp [Nat.mod_one]

/-! ### Spokes listed by key -/

section Defs

variable (K : Disk V D F) (a₀ : D)

/-- Keys of the spokes. -/
noncomputable def keys : Finset ℕ := (Finset.univ.filter (IsSpoke K)).image (key K a₀)

/-- Number of spokes. -/
noncomputable def nS : ℕ := (keys K a₀).card

/-- Key at position `t`, read modulo the number of spokes. -/
noncomputable def kpos (t : ℕ) : ℕ :=
  if h : 0 < nS K a₀ then
    (keys K a₀).orderEmbOfFin (k := nS K a₀) rfl ⟨t % nS K a₀, Nat.mod_lt _ h⟩
  else 0

/-- The spoke with key `k`. -/
noncomputable def spkOf (k : ℕ) : D :=
  if h : ∃ d, IsSpoke K d ∧ key K a₀ d = k then Classical.choose h else a₀

/-- The spoke at position `t`. -/
noncomputable def spk (t : ℕ) : D := spkOf K a₀ (kpos K a₀ t)

/-- Interior end of the spoke at position `t`. -/
noncomputable def lab (t : ℕ) : V := K.tail (K.reverse (spk K a₀ t))

end Defs

variable {K : Disk V D F} {a₀ : D}

theorem kpos_mod (t : ℕ) : kpos K a₀ (t % nS K a₀) = kpos K a₀ t := by
  unfold kpos
  split_ifs with h
  · congr 1; exact Fin.ext (Nat.mod_mod _ _)
  · rfl

theorem spk_mod (t : ℕ) : spk K a₀ (t % nS K a₀) = spk K a₀ t := by
  unfold spk; rw [kpos_mod]

theorem spk_add (t : ℕ) : spk K a₀ (t + nS K a₀) = spk K a₀ t := by
  rw [← spk_mod, Nat.add_mod_right, spk_mod]

section Pos

variable (hN : 0 < nS K a₀)
include hN

theorem kpos_mem (t : ℕ) : kpos K a₀ t ∈ keys K a₀ := by
  unfold kpos; rw [dif_pos hN]; exact Finset.orderEmbOfFin_mem _ _ _

theorem spk_spec (t : ℕ) : IsSpoke K (spk K a₀ t) ∧ key K a₀ (spk K a₀ t) = kpos K a₀ t := by
  have h : ∃ d, IsSpoke K d ∧ key K a₀ d = kpos K a₀ t := by
    obtain ⟨d, hd, e⟩ := Finset.mem_image.mp (kpos_mem hN t)
    exact ⟨d, (Finset.mem_filter.mp hd).2, e⟩
  unfold spk spkOf; rw [dif_pos h]; exact Classical.choose_spec h

theorem kpos_lt_iff (t t' : ℕ) : kpos K a₀ t < kpos K a₀ t' ↔ t % nS K a₀ < t' % nS K a₀ := by
  unfold kpos; rw [dif_pos hN, dif_pos hN, OrderEmbedding.lt_iff_lt, Fin.mk_lt_mk]

theorem key_spk_lt_iff (t t' : ℕ) :
    key K a₀ (spk K a₀ t) < key K a₀ (spk K a₀ t') ↔ t % nS K a₀ < t' % nS K a₀ := by
  rw [(spk_spec hN t).2, (spk_spec hN t').2, kpos_lt_iff hN]

theorem spk_eq_iff (t t' : ℕ) : spk K a₀ t = spk K a₀ t' ↔ t % nS K a₀ = t' % nS K a₀ := by
  constructor
  · intro h
    have h1 := (key_spk_lt_iff hN t t').not.mp (by rw [h]; exact lt_irrefl _)
    have h2 := (key_spk_lt_iff hN t' t).not.mp (by rw [h]; exact lt_irrefl _)
    omega
  · intro h; rw [← spk_mod t, h, spk_mod]

end Pos

section Rim

variable (h₀ : K.face a₀ = none)
include h₀

theorem nS_eq : nS K a₀ = (Finset.univ.filter (IsSpoke K)).card := by
  unfold nS keys
  exact Finset.card_image_of_injOn fun d hd e he h =>
    key_injective a₀ h₀ (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp he).2.1 h

theorem nS_pos {d : D} (hd : IsSpoke K d) : 0 < nS K a₀ := by
  rw [nS_eq h₀]
  exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩

theorem spk_surj (hN : 0 < nS K a₀) {d : D} (hd : IsSpoke K d) :
    ∃ t < nS K a₀, spk K a₀ t = d := by
  have hk : key K a₀ d ∈ (keys K a₀ : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩))
  rw [← Finset.range_orderEmbOfFin (keys K a₀) (k := nS K a₀) rfl] at hk
  obtain ⟨i, hi⟩ := hk
  refine ⟨i.val, i.isLt, key_injective a₀ h₀ (spk_spec hN i.val).1.1 hd.1 ?_⟩
  rw [(spk_spec hN _).2, ← hi]
  unfold kpos; rw [dif_pos hN]
  congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

end Rim

/-! ### The word -/

theorem iadj_symm {x y : V} (h : IAdj K x y) : IAdj K y x := by
  obtain ⟨hx, hy, d, rfl, rfl⟩ := h
  exact ⟨hy, hx, K.reverse d, rfl, congrArg K.tail (K.reverse_involutive d)⟩

section Word

variable [DecidableEq V] [DecidableEq F] (hreg : K.Regular) (h₀ : K.face a₀ = none) (hN : 0 < nS K a₀)

include hreg h₀ hN in
theorem word_degree (v : V) (hv : ¬ K.OnBoundary v) :
    ((Finset.range (nS K a₀)).filter fun t => lab K a₀ t = v).card +
      (K.interiorVertices.filter (IAdj K v)).card = 5 := by
  have hdeg := hreg.1 v hv
  unfold degree at hdeg
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun d => K.tail d = v)
    (p := fun d => K.OnBoundary (K.tail (K.reverse d)))
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have h1 : ((Finset.range (nS K a₀)).filter fun t => lab K a₀ t = v).card =
      (Finset.univ.filter fun d => K.tail d = v ∧ K.OnBoundary (K.tail (K.reverse d))).card := by
    apply Finset.card_bij (fun t _ => K.reverse (spk K a₀ t))
    · intro t ht
      obtain ⟨-, hl⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, ?_⟩
      rw [K.reverse_involutive]; exact (spk_spec hN t).1.1
    · intro t ht t' ht' h
      have := (spk_eq_iff hN t t').mp (K.reverse.injective h)
      rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ht).1),
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ht').1)] at this
    · intro d hd
      obtain ⟨hdv, hdb⟩ := (Finset.mem_filter.mp hd).2
      have hs : IsSpoke K (K.reverse d) := ⟨hdb, by rw [K.reverse_involutive, hdv]; exact hv⟩
      obtain ⟨t, ht, e⟩ := spk_surj h₀ hN hs
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ?_⟩, ?_⟩
      · unfold lab; rw [e, K.reverse_involutive, hdv]
      · rw [e, K.reverse_involutive]
  have h2 : (K.interiorVertices.filter (IAdj K v)).card =
      (Finset.univ.filter fun d => K.tail d = v ∧ ¬ K.OnBoundary (K.tail (K.reverse d))).card := by
    symm
    apply Finset.card_bij (fun d _ => K.tail (K.reverse d))
    · intro d hd
      obtain ⟨hdv, hdb⟩ := (Finset.mem_filter.mp hd).2
      exact Finset.mem_filter.mpr ⟨(K.mem_interiorVertices _).mpr hdb, hv, hdb, d, hdv, rfl⟩
    · intro d hd d' hd' h
      exact K.unique_dart (Prod.ext
        ((Finset.mem_filter.mp hd).2.1.trans (Finset.mem_filter.mp hd').2.1.symm) h)
    · intro w hw
      obtain ⟨-, hw', d, hdv, hdw⟩ := (Finset.mem_filter.mp hw).2
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv, hdw ▸ hw'⟩, hdw⟩
  rw [h1, h2]; omega

omit [DecidableEq V] [DecidableEq F] in
include h₀ hN in
theorem word_sep (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hda : d < a + nS K a₀)
    (hP : lab K a₀ a = lab K a₀ c ∨ IAdj K (lab K a₀ a) (lab K a₀ c))
    (hba : lab K a₀ b ≠ lab K a₀ a) (hbc' : lab K a₀ b ≠ lab K a₀ c)
    (hda' : lab K a₀ d ≠ lab K a₀ a) (hdc : lab K a₀ d ≠ lab K a₀ c) :
    ¬ Relation.ReflTransGen
      (fun x y => x ≠ lab K a₀ a ∧ x ≠ lab K a₀ c ∧ y ≠ lab K a₀ a ∧ y ≠ lab K a₀ c ∧
        IAdj K x y)
      (lab K a₀ b) (lab K a₀ d) := by
  have hra := Nat.mod_lt a hN
  have wb := mod_window hN (le_of_lt hab) (by omega : b < a + nS K a₀)
  have wc := mod_window hN (by omega : a ≤ c) (by omega : c < a + nS K a₀)
  have wd := mod_window hN (by omega : a ≤ d) hda
  have sp := fun t => (spk_spec hN t).1
  by_cases hcase : a % nS K a₀ < c % nS K a₀
  · exact sep_geo h₀ (sp a) (sp c) (sp b) (sp d) ((key_spk_lt_iff hN a c).mpr hcase)
      ⟨(key_spk_lt_iff hN a b).mpr (by omega), (key_spk_lt_iff hN b c).mpr (by omega)⟩
      (by rw [key_spk_lt_iff hN, key_spk_lt_iff hN]; omega) hP hba hbc' hda' hdc
  · intro hw
    have hw' := Relation.ReflTransGen.swap _ _ hw
    exact sep_geo h₀ (sp c) (sp a) (sp d) (sp b) ((key_spk_lt_iff hN c a).mpr (by omega))
      ⟨(key_spk_lt_iff hN c d).mpr (by omega), (key_spk_lt_iff hN d a).mpr (by omega)⟩
      (by rw [key_spk_lt_iff hN, key_spk_lt_iff hN]; omega)
      (hP.imp Eq.symm iadj_symm) hdc hda' hbc' hba
      (Relation.ReflTransGen.mono (fun x y h =>
        ⟨h.2.2.2.1, h.2.2.1, h.2.1, h.1, iadj_symm h.2.2.2.2⟩) _ _ hw')

/-- The spoke word of a disk. -/
noncomputable def word : Word.SpokeWord V where
  N := nS K a₀
  hN := hN
  L := lab K a₀
  periodic t := by unfold lab; rw [spk_add]
  interior := K.interiorVertices
  adj := IAdj K
  adj_symm := iadj_symm
  adj_irrefl x h := by
    obtain ⟨-, -, d, hd1, hd2⟩ := h
    exact K.endpoints_ne d (hd1.trans hd2.symm)
  label_interior t := (K.mem_interiorVertices _).mpr (spk_spec hN t).1.2
  adj_interior h := (K.mem_interiorVertices _).mpr h.1
  degree v hv := by
    have := word_degree hreg h₀ hN v ((K.mem_interiorVertices v).mp hv)
    convert this
  sep := word_sep h₀ hN

theorem word_N : (word hreg h₀ hN).N = nS K a₀ := rfl
theorem word_L : (word hreg h₀ hN).L = lab K a₀ := rfl
theorem word_interior : (word hreg h₀ hN).interior = K.interiorVertices := rfl

end Word

/-! ### Mids -/

section Mid

variable (h₀ : K.face a₀ = none) (hN : 0 < nS K a₀)

/-- Three equal consecutive labels. -/
def MidAt (K : Disk V D F) (a₀ : D) (t : ℕ) : Prop :=
  lab K a₀ t = lab K a₀ (t + 1) ∧ lab K a₀ (t + 1) = lab K a₀ (t + 2)

include h₀ hN

theorem rpos_lt (t : ℕ) : rpos K a₀ (spk K a₀ t) < K.boundaryLength :=
  (rpos_spec a₀ h₀ (spk_spec hN t).1.1).1

theorem rpos_mono {i j : ℕ} (hj : j < nS K a₀) (h : i < j) :
    rpos K a₀ (spk K a₀ i) ≤ rpos K a₀ (spk K a₀ j) := by
  have hm : i % nS K a₀ < j % nS K a₀ := by
    rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (by omega)]; exact h
  have := (key_lt_iff a₀ h₀ (spk_spec hN i).1.1 (spk_spec hN j).1.1).mp
    ((key_spk_lt_iff hN i j).mpr hm)
  omega

theorem tail_spk_eq_iff (t t' : ℕ) :
    K.tail (spk K a₀ t) = K.tail (spk K a₀ t') ↔
      rpos K a₀ (spk K a₀ t) = rpos K a₀ (spk K a₀ t') := by
  have h1 := rpos_spec a₀ h₀ (spk_spec hN t).1.1
  have h2 := rpos_spec a₀ h₀ (spk_spec hN t').1.1
  constructor
  · intro h; exact rpos_eq a₀ h₀ h2.1 (h2.2.trans h.symm)
  · intro h; rw [← h1.2, ← h2.2, h]

omit h₀ in
theorem mod_eq_of_tail_lab {t t' : ℕ} (ht : K.tail (spk K a₀ t) = K.tail (spk K a₀ t'))
    (hl : lab K a₀ t = lab K a₀ t') : t % nS K a₀ = t' % nS K a₀ :=
  (spk_eq_iff hN t t').mp (K.unique_dart (Prod.ext ht hl))

/-- The middle spoke of a mid is the only spoke at its rim vertex. -/
theorem mid_alone {t : ℕ} (hm : MidAt K a₀ t) {e : D} (he : IsSpoke K e)
    (het : K.tail e = K.tail (spk K a₀ (t + 1))) : e = spk K a₀ (t + 1) := by
  obtain ⟨j, hj, rfl⟩ := spk_surj h₀ hN he
  by_contra hne
  have hjm : j % nS K a₀ ≠ (t + 1) % nS K a₀ := fun h => hne ((spk_eq_iff hN _ _).mpr h)
  rw [Nat.mod_eq_of_lt hj] at hjm
  have hrj := (tail_spk_eq_iff h₀ hN j (t + 1)).mp het
  have c1 := succ_mod_cases hN t
  have c2 := succ_mod_cases hN (t + 1)
  rw [show t + 1 + 1 = t + 2 by omega] at c2
  have hmt := Nat.mod_lt t hN
  have hm1 := Nat.mod_lt (t + 1) hN
  have hm2 := Nat.mod_lt (t + 2) hN
  have r1 : rpos K a₀ (spk K a₀ (t + 1)) = rpos K a₀ (spk K a₀ ((t + 1) % nS K a₀)) := by
    rw [spk_mod]
  have r0 : rpos K a₀ (spk K a₀ t) = rpos K a₀ (spk K a₀ (t % nS K a₀)) := by rw [spk_mod]
  have r2 : rpos K a₀ (spk K a₀ (t + 2)) = rpos K a₀ (spk K a₀ ((t + 2) % nS K a₀)) := by
    rw [spk_mod]
  rcases Nat.lt_or_gt_of_ne hjm with hlt | hgt
  · have ht1 : (t + 1) % nS K a₀ = t % nS K a₀ + 1 := by omega
    have hle1 := rpos_mono h₀ hN hm1 (show t % nS K a₀ < (t + 1) % nS K a₀ by omega)
    have hle2 : rpos K a₀ (spk K a₀ j) ≤ rpos K a₀ (spk K a₀ (t % nS K a₀)) := by
      rcases Nat.lt_or_ge j (t % nS K a₀) with h | h
      · exact rpos_mono h₀ hN hmt h
      · have : j = t % nS K a₀ := by omega
        rw [this]
    have := mod_eq_of_tail_lab hN ((tail_spk_eq_iff h₀ hN t (t + 1)).mpr (by omega)) hm.1
    omega
  · have ht2 : (t + 2) % nS K a₀ = (t + 1) % nS K a₀ + 1 := by omega
    have hle1 := rpos_mono h₀ hN hm2 (show (t + 1) % nS K a₀ < (t + 2) % nS K a₀ by omega)
    have hle2 : rpos K a₀ (spk K a₀ ((t + 2) % nS K a₀)) ≤ rpos K a₀ (spk K a₀ j) := by
      rcases Nat.lt_or_ge ((t + 2) % nS K a₀) j with h | h
      · exact rpos_mono h₀ hN hj h
      · have : j = (t + 2) % nS K a₀ := by omega
        rw [this]
    have := mod_eq_of_tail_lab hN ((tail_spk_eq_iff h₀ hN (t + 1) (t + 2)).mpr (by omega)) hm.2
    omega

theorem alone_res {t : ℕ} (hm : MidAt K a₀ t) {i : ℕ} (hi : i < nS K a₀)
    (hR : rpos K a₀ (spk K a₀ i) = rpos K a₀ (spk K a₀ ((t + 1) % nS K a₀))) :
    i = (t + 1) % nS K a₀ := by
  have h1 : K.tail (spk K a₀ i) = K.tail (spk K a₀ (t + 1)) := by
    rw [← spk_mod (t + 1)]; exact (tail_spk_eq_iff h₀ hN _ _).mpr hR
  have := (spk_eq_iff hN _ _).mp (mid_alone h₀ hN hm (spk_spec hN i).1 h1)
  rwa [Nat.mod_eq_of_lt hi] at this

/-- Two mids with different labels have their middle spokes at different
rim vertices. -/
theorem mid_tail_ne {t t' : ℕ} (hm : MidAt K a₀ t) (hm' : MidAt K a₀ t')
    (hne : lab K a₀ t ≠ lab K a₀ t') :
    K.tail (spk K a₀ (t + 1)) ≠ K.tail (spk K a₀ (t' + 1)) := by
  intro h
  have := mid_alone h₀ hN hm (spk_spec hN (t' + 1)).1 h.symm
  apply hne
  rw [hm.1, hm'.1]; unfold lab; rw [this]

theorem not_rimAdj_mids {t t' : ℕ} (hm : MidAt K a₀ t) (hm' : MidAt K a₀ t')
    (hne : lab K a₀ t ≠ lab K a₀ t') :
    ¬ RimAdj K (K.tail (spk K a₀ (t + 1))) (K.tail (spk K a₀ (t' + 1))) := by
  rintro ⟨d, hd, hdu, hdw⟩
  have hx := Nat.mod_lt (t + 1) hN
  have hy := Nat.mod_lt (t' + 1) hN
  obtain ⟨r, hr, hrd⟩ := rim_surj a₀ h₀ ⟨d, rfl, hd⟩
  have hdr : rimDart K a₀ r = d := K.face_simple _ _ ((rimDart_face a₀ h₀ r).trans hd.symm) hrd
  have hRx : rpos K a₀ (spk K a₀ ((t + 1) % nS K a₀)) = r := by
    rw [spk_mod]; exact rpos_eq a₀ h₀ hr (hrd.trans hdu)
  have hw : K.tail (rimDart K a₀ (r + 1)) = K.tail (spk K a₀ (t' + 1)) := by
    rw [← rimDart_head, hdr, hdw]
  have c := succ_mod_cases hN (t + 1)
  rw [show t + 1 + 1 = t + 2 by omega] at c
  have h2 := Nat.mod_lt (t + 2) hN
  have hstep : (t + 2) % nS K a₀ = (t' + 1) % nS K a₀ := by
    rcases Nat.lt_or_ge (r + 1) K.boundaryLength with hrb | hrb
    · have hRy : rpos K a₀ (spk K a₀ ((t' + 1) % nS K a₀)) = r + 1 := by
        rw [spk_mod]; exact rpos_eq a₀ h₀ hrb hw
      have hxy : (t + 1) % nS K a₀ < (t' + 1) % nS K a₀ := by
        rcases Nat.lt_trichotomy ((t + 1) % nS K a₀) ((t' + 1) % nS K a₀) with h | h | h
        · exact h
        · rw [h] at hRx; omega
        · have := rpos_mono h₀ hN hx h; omega
      have hx1 : (t + 2) % nS K a₀ = (t + 1) % nS K a₀ + 1 := by omega
      rw [hx1]
      by_contra hc
      have hlt : (t + 1) % nS K a₀ + 1 < (t' + 1) % nS K a₀ := by omega
      have m1 := rpos_mono h₀ hN hy hlt
      have m2 := rpos_mono h₀ hN (by omega : (t + 1) % nS K a₀ + 1 < nS K a₀)
        (Nat.lt_succ_self ((t + 1) % nS K a₀))
      rcases Nat.lt_or_ge (rpos K a₀ (spk K a₀ ((t + 1) % nS K a₀ + 1))) (r + 1) with h | h
      · have := alone_res h₀ hN hm (i := (t + 1) % nS K a₀ + 1) (by omega) (by omega)
        omega
      · have := alone_res h₀ hN hm' (i := (t + 1) % nS K a₀ + 1) (by omega) (by omega)
        omega
    · have hrb' : r + 1 = K.boundaryLength := by omega
      have hw0 : K.tail (rimDart K a₀ 0) = K.tail (spk K a₀ (t' + 1)) := by
        have := rimDart_add_period a₀ h₀ 0
        rw [Nat.zero_add, ← hrb'] at this
        rw [← this]; exact hw
      have hRy : rpos K a₀ (spk K a₀ ((t' + 1) % nS K a₀)) = 0 := by
        rw [spk_mod]; exact rpos_eq a₀ h₀ (by omega) hw0
      have hy0 : (t' + 1) % nS K a₀ = 0 := by
        by_contra hc
        have m := rpos_mono h₀ hN hy (Nat.pos_of_ne_zero hc)
        have := alone_res h₀ hN hm' (i := 0) hN (by omega)
        omega
      rw [hy0]
      rcases c with h | h
      · have m := rpos_mono h₀ hN (i := (t + 1) % nS K a₀) (j := nS K a₀ - 1) (by omega)
          (by omega)
        have hl := rpos_lt h₀ hN (nS K a₀ - 1)
        have := alone_res h₀ hN hm (i := nS K a₀ - 1) (by omega) (by omega)
        omega
      · exact h.1
  have := (spk_eq_iff hN (t + 2) (t' + 1)).mpr hstep
  apply hne
  calc lab K a₀ t = lab K a₀ (t + 2) := hm.1.trans hm.2
    _ = lab K a₀ (t' + 1) := by unfold lab; rw [this]
    _ = lab K a₀ t' := hm'.1.symm

theorem not_rimEdge_mids {t t' : ℕ} (hm : MidAt K a₀ t) (hm' : MidAt K a₀ t')
    (hne : lab K a₀ t ≠ lab K a₀ t') :
    ¬ RimEdge K (K.tail (spk K a₀ (t + 1))) (K.tail (spk K a₀ (t' + 1))) := by
  rintro (h | h)
  · exact not_rimAdj_mids h₀ hN hm hm' hne h
  · exact not_rimAdj_mids h₀ hN hm' hm (Ne.symm hne) h

/-- Spokes at a rim vertex. -/
noncomputable def spokesAt' (K : Disk V D F) (u : V) : Finset D :=
  Finset.univ.filter fun e => K.tail e = u ∧ ¬ K.OnBoundary (K.tail (K.reverse e))

/-- The rim vertex of the middle spoke of a mid has exactly one spoke. -/
theorem card_spokesAt_mid {t : ℕ} (hm : MidAt K a₀ t) :
    (spokesAt' K (K.tail (spk K a₀ (t + 1)))).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨spk K a₀ (t + 1), ?_⟩
  ext e
  simp only [spokesAt', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨he1, he2⟩
    exact mid_alone h₀ hN hm ⟨he1 ▸ (spk_spec hN (t + 1)).1.1, he2⟩ he1
  · rintro rfl; exact ⟨rfl, (spk_spec hN (t + 1)).1.2⟩

end Mid

section Low

variable [DecidableEq V] [DecidableEq D] [DecidableEq F]
  (h₀ : K.face a₀ = none) (hN : 0 < nS K a₀)

omit [DecidableEq F] in
include h₀ hN in
theorem low_of_mid (hch : Chordless K) {t : ℕ} (hm : MidAt K a₀ t) :
    Low K (K.tail (spk K a₀ (t + 1))) := by
  have hb := (spk_spec hN (t + 1)).1.1
  refine ⟨hb, ?_⟩
  have h := K.degree_le_inward_add_two hch hb
  have h1 := card_spokesAt_mid h₀ hN hm
  calc K.degree _ ≤ _ := h
    _ = (spokesAt' K (K.tail (spk K a₀ (t + 1)))).card + 2 := by
      congr 1; congr 1; ext e; simp [spokesAt']
    _ = 3 := by rw [h1]

end Low

end Pentagulation.Hand.Geo
