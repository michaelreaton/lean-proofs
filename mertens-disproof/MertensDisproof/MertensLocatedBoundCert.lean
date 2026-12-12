module

public import MertensDisproof.MertensCert.Final
public import MertensDisproof.MertensLocatedBoundZeta

@[expose] public section

/-!
# Extra kernel checks on the existing Mertens certificate

The coarse and fine cells of `MertensCert` are reused unchanged.  Here the kernel checks three
further boolean facts about the same data:

* `shrunk_links_ok`: every hole still contains a fine-zero interval after its radius is reduced
  by `1/2048`, so the linked zero lies well inside its hole;
* `geo_ok`: `Q = 65536` in every coarse cell, and the hole radii are compatible with that shrink;
* `margins_ok`: every listed ordinate lies in `[1/2, T - 1/2]`.

`cert_zeros` repackages `glue_ok` so that the list of fine zeros is available by name.
-/

namespace MertensDisproof.MertensLocatedBound

open MertensDisproof MertensDisproof.Cert

theorem shrunk_links_ok :
    cells.all (fun c => linkChk fG.Td fG.Dl (fps.map FP.Tn) (shrinkHoles c)) = true := by
  decide +kernel

theorem geo_ok : cells.all geoChk = true := by
  decide +kernel

/-- Each fine centre is at least `1/2 + 1/Dl` from `0` and from `T`. -/
def marginChk (g : FG) (p : FP) : Bool :=
  decide (g.Td * g.Dl + 2 * g.Td ≤ 2 * p.Tn * g.Dl ∧
    2 * (p.Tn * g.Dl + g.Td) * g.TTd + g.TTd * g.Td * g.Dl ≤ 2 * g.TTn * g.Td * g.Dl)

theorem margins_ok : fps.all (marginChk fG) = true := by
  decide +kernel

theorem fps_length : fps.length = 500 := by
  decide +kernel

theorem params_ok : fG.TTn = 51967 ∧ fG.TTd = 64 ∧ fG.Yd = 1024 ∧
    10 ^ 192 * 1024 ≤ fG.Yn ∧ fG.Yn ≤ 2 * 10 ^ 192 * 1024 ∧
    cD = 1329227995784915884304521879603543061 := by
  decide +kernel

theorem glue_data {g : FG} {fps : List FP} {cells : List CP} {start : ℤ × ℕ} {cn cd : ℕ}
    (hfl : ∀ x ∈ g.logs, LogValid g.D x) (hfb : BernList 2 g.bs)
    (hfbb : betaB g.M / (g.M.factorial : ℝ) ≤ (g.bbn : ℝ) / g.bbd)
    (hfine : ∀ p ∈ fps, fineChk g p = true)
    (hglue : glueChk g fps cells start cn cd = true) :
    ∃ gs : List ℝ, List.Forall₂ (FineOK g) fps gs ∧ gs.Nodup ∧
      0 < g.Td ∧ 0 < g.Dl ∧ start.1 < 0 ∧ 0 < start.2 ∧
      (g.TTn : ℝ) / g.TTd ≤ ((chainEnd start cells).1 : ℝ) / (chainEnd start cells).2 ∧
      (cn : ℝ) / cd < (Ssum (tri ((g.TTn : ℝ) / g.TTd)) (zset gs) ((g.Yn : ℝ) / g.Yd)).re := by
  unfold glueChk at hglue
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hglue
  obtain ⟨⟨⟨hpos, hsep⟩, hchain⟩, hsum⟩ := hglue
  obtain ⟨hD, hTd, hDl, hTTn, hTTd, hcd, hs1, hs2⟩ := hpos
  have hDr : (0 : ℝ) < g.D := by exact_mod_cast hD
  have hTTdr : (0 : ℝ) < g.TTd := by exact_mod_cast hTTd
  have hcdr : (0 : ℝ) < cd := by exact_mod_cast hcd
  obtain ⟨gs, hgs⟩ := exists_forall₂ fps fun p hp => fineChk_sound hfl hfb hfbb (hfine p hp)
  have hnodup : gs.Nodup :=
    nodup_of_forall₂ (R := fun a b : FP => a.Tn * g.Dl + 2 * g.Td < b.Tn * g.Dl)
      (fun a b x y hR ha hb => fineOK_sep hTd hDl hR ha hb) hgs
      (List.pairwise_map.mp (sepChk_sound _ hsep))
  have hmem : ∀ γ ∈ gs, ∃ p ∈ fps, FineOK g p γ := forall₂_mem_right hgs
  have hend := (chain_sound cells start hs2).1
  have hendr : (0 : ℝ) < (chainEnd start cells).2 := by exact_mod_cast hend
  have hchr : (g.TTn : ℝ) * (chainEnd start cells).2 ≤
      ((chainEnd start cells).1 : ℝ) * g.TTd := by exact_mod_cast hchain
  have hTend : (g.TTn : ℝ) / g.TTd ≤
      ((chainEnd start cells).1 : ℝ) / (chainEnd start cells).2 := by
    rw [div_le_div_iff₀ hTTdr hendr]; exact hchr
  refine ⟨gs, hgs, hnodup, hTd, hDl, hs1, hs2, hTend, ?_⟩
  rw [ssum_zset _ _ hnodup fun γ hγ => (let ⟨_, _, hp⟩ := hmem γ hγ; hp.2.1)]
  have hle := sum_le_of_forall₂ (P := FineOK g) (f := fun p => (p.lo : ℝ))
    (h := fun γ => (g.D : ℝ) * (2 * (tri ((g.TTn : ℝ) / g.TTd) γ *
      (res γ * eexp γ ((g.Yn : ℝ) / g.Yd)).re)))
    (fun p x hp => hp.2.2.2.2.2) hgs
  rw [List.sum_map_mul_left] at hle
  have hcast : (fps.map fun p => (p.lo : ℝ)).sum = (((fps.map FP.lo).sum : ℤ) : ℝ) := by
    rw [Int.cast_list_sum, List.map_map]
    rfl
  rw [hcast] at hle
  have hsumr : (cn : ℝ) * g.D < (((fps.map FP.lo).sum : ℤ) : ℝ) * cd := by exact_mod_cast hsum
  rw [div_lt_iff₀ hcdr]
  have := mul_le_mul_of_nonneg_right hle hcdr.le
  generalize (gs.map fun γ => 2 * (tri ((g.TTn : ℝ) / g.TTd) γ *
      (res γ * eexp γ ((g.Yn : ℝ) / g.Yd)).re)).sum = S at this ⊢
  have h5 : (cn : ℝ) * g.D < S * cd * g.D := by linarith
  exact lt_of_mul_lt_mul_right h5 hDr.le

/-- The 500 certified zeros, with everything the located bound needs about them. -/
theorem cert_zeros : ∃ gs : List ℝ, List.Forall₂ (FineOK fG) fps gs ∧ gs.Nodup ∧
    0 < fG.Td ∧ 0 < fG.Dl ∧
    (fG.TTn : ℝ) / fG.TTd ≤ ((chainEnd (-1, 16) cells).1 : ℝ) / (chainEnd (-1, 16) cells).2 ∧
    (109 : ℝ) / 100 <
      (Ssum (tri ((fG.TTn : ℝ) / fG.TTd)) (zset gs) ((fG.Yn : ℝ) / fG.Yd)).re := by
  obtain ⟨gs, h1, h2, h3, h4, -, -, h7, h8⟩ := glue_data (logsChk_sound fLogs_ok)
    (bernChk_sound fBern_ok).1 (bernChk_sound fBern_ok).2.2 fps_ok glue_ok
  exact ⟨gs, h1, h2, h3, h4, h7, by exact_mod_cast h8⟩

end MertensDisproof.MertensLocatedBound
