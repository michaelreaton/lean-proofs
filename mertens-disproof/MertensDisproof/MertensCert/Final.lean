module

public import MertensDisproof.MertensCert.Fine01
public import MertensDisproof.MertensCert.Fine02
public import MertensDisproof.MertensCert.Fine03
public import MertensDisproof.MertensCert.Fine04
public import MertensDisproof.MertensCert.Fine05
public import MertensDisproof.MertensCert.Fine06
public import MertensDisproof.MertensCert.Fine07
public import MertensDisproof.MertensCert.Fine08
public import MertensDisproof.MertensCert.Fine09
public import MertensDisproof.MertensCert.Fine10
public import MertensDisproof.MertensCert.Fine11
public import MertensDisproof.MertensCert.Fine12
public import MertensDisproof.MertensCert.Fine13
public import MertensDisproof.MertensCert.Fine14
public import MertensDisproof.MertensCert.Fine15
public import MertensDisproof.MertensCert.Fine16
public import MertensDisproof.MertensCert.Fine17
public import MertensDisproof.MertensCert.Fine18
public import MertensDisproof.MertensCert.Fine19
public import MertensDisproof.MertensCert.Fine20
public import MertensDisproof.MertensCert.Fine21
public import MertensDisproof.MertensCert.Fine22
public import MertensDisproof.MertensCert.Fine23
public import MertensDisproof.MertensCert.Fine24
public import MertensDisproof.MertensCert.Fine25
public import MertensDisproof.MertensCert.Fine26
public import MertensDisproof.MertensCert.Fine27
public import MertensDisproof.MertensCert.Fine28
public import MertensDisproof.MertensCert.Fine29
public import MertensDisproof.MertensCert.Fine30
public import MertensDisproof.MertensCert.Fine31
public import MertensDisproof.MertensCert.Fine32
public import MertensDisproof.MertensCert.Fine33
public import MertensDisproof.MertensCert.Fine34
public import MertensDisproof.MertensCert.Fine35
public import MertensDisproof.MertensCert.Fine36
public import MertensDisproof.MertensCert.Fine37
public import MertensDisproof.MertensCert.Fine38
public import MertensDisproof.MertensCert.Fine39
public import MertensDisproof.MertensCert.Fine40
public import MertensDisproof.MertensCert.Fine41
public import MertensDisproof.MertensCert.Fine42
public import MertensDisproof.MertensCert.Fine43
public import MertensDisproof.MertensCert.Fine44
public import MertensDisproof.MertensCert.Fine45
public import MertensDisproof.MertensCert.Fine46
public import MertensDisproof.MertensCert.Fine47
public import MertensDisproof.MertensCert.Fine48
public import MertensDisproof.MertensCert.Fine49
public import MertensDisproof.MertensCert.Fine50
public import MertensDisproof.MertensCert.Coarse01
public import MertensDisproof.MertensCert.Coarse02
public import MertensDisproof.MertensCert.Coarse03
public import MertensDisproof.MertensCert.Coarse04
public import MertensDisproof.MertensCert.Coarse05
public import MertensDisproof.MertensCert.Coarse06
public import MertensDisproof.MertensCert.Coarse07
public import MertensDisproof.MertensCert.Coarse08
public import MertensDisproof.MertensCert.Coarse09
public import MertensDisproof.MertensCert.Coarse10
public import MertensDisproof.MertensCert.Coarse11
public import MertensDisproof.MertensCert.Coarse12
public import MertensDisproof.MertensCert.Coarse13
public import MertensDisproof.MertensCert.Coarse14
public import MertensDisproof.MertensCert.Coarse15
public import MertensDisproof.MertensCert.Coarse16
public import MertensDisproof.MertensCert.Coarse17
public import MertensDisproof.MertensCert.Coarse18
public import MertensDisproof.MertensCert.Coarse19
public import MertensDisproof.MertensCert.Coarse20
public import MertensDisproof.MertensCert.Coarse21
public import MertensDisproof.MertensCert.Coarse22
public import MertensDisproof.MertensCert.Coarse23
public import MertensDisproof.MertensCert.Coarse24
public import MertensDisproof.MertensCert.Coarse25
public import MertensDisproof.MertensCert.Coarse26
public import MertensDisproof.MertensCert.Coarse27
public import MertensDisproof.MertensCert.Coarse28
public import MertensDisproof.MertensCert.Coarse29
public import MertensDisproof.MertensCert.Coarse30
public import MertensDisproof.MertensCert.Coarse31
public import MertensDisproof.MertensCert.Coarse32
public import MertensDisproof.MertensCert.Coarse33
public import MertensDisproof.MertensCert.Coarse34
public import MertensDisproof.MertensCert.Coarse35
public import MertensDisproof.MertensCert.Coarse36
public import MertensDisproof.MertensCert.Coarse37
public import MertensDisproof.MertensCert.Coarse38
public import MertensDisproof.MertensCert.Coarse39
public import MertensDisproof.MertensCert.Coarse40
public import MertensDisproof.MertensCert.Coarse41
public import MertensDisproof.MertensCert.Coarse42
public import MertensDisproof.MertensCert.Coarse43
public import MertensDisproof.MertensCert.Coarse44
public import MertensDisproof.MertensCert.Coarse45
public import MertensDisproof.MertensCert.Coarse46
public import MertensDisproof.MertensCert.Coarse47
public import MertensDisproof.MertensCert.Coarse48
public import MertensDisproof.MertensCert.Coarse49
public import MertensDisproof.MertensCert.Coarse50

@[expose] public section

/-! The Mertens conjecture is false (Odlyzko–te Riele 1985): assembly of the kernel-checked
certificate.  Generated file. -/

namespace MertensDisproof.Cert

open MertensDisproof

/-- The fine cells, one for each of the first 500 zeros. -/
def fps : List FP := fineChunk01 ++ (fineChunk02 ++ (fineChunk03 ++ (fineChunk04 ++ (fineChunk05 ++ (fineChunk06 ++ (fineChunk07 ++ (fineChunk08 ++ (fineChunk09 ++ (fineChunk10 ++ (fineChunk11 ++ (fineChunk12 ++ (fineChunk13 ++ (fineChunk14 ++ (fineChunk15 ++ (fineChunk16 ++ (fineChunk17 ++ (fineChunk18 ++ (fineChunk19 ++ (fineChunk20 ++ (fineChunk21 ++ (fineChunk22 ++ (fineChunk23 ++ (fineChunk24 ++ (fineChunk25 ++ (fineChunk26 ++ (fineChunk27 ++ (fineChunk28 ++ (fineChunk29 ++ (fineChunk30 ++ (fineChunk31 ++ (fineChunk32 ++ (fineChunk33 ++ (fineChunk34 ++ (fineChunk35 ++ (fineChunk36 ++ (fineChunk37 ++ (fineChunk38 ++ (fineChunk39 ++ (fineChunk40 ++ (fineChunk41 ++ (fineChunk42 ++ (fineChunk43 ++ (fineChunk44 ++ (fineChunk45 ++ (fineChunk46 ++ (fineChunk47 ++ (fineChunk48 ++ (fineChunk49 ++ (fineChunk50)))))))))))))))))))))))))))))))))))))))))))))))))

/-- The coarse cells covering `[0, T]`. -/
def cells : List CP := coarseChunk01 ++ (coarseChunk02 ++ (coarseChunk03 ++ (coarseChunk04 ++ (coarseChunk05 ++ (coarseChunk06 ++ (coarseChunk07 ++ (coarseChunk08 ++ (coarseChunk09 ++ (coarseChunk10 ++ (coarseChunk11 ++ (coarseChunk12 ++ (coarseChunk13 ++ (coarseChunk14 ++ (coarseChunk15 ++ (coarseChunk16 ++ (coarseChunk17 ++ (coarseChunk18 ++ (coarseChunk19 ++ (coarseChunk20 ++ (coarseChunk21 ++ (coarseChunk22 ++ (coarseChunk23 ++ (coarseChunk24 ++ (coarseChunk25 ++ (coarseChunk26 ++ (coarseChunk27 ++ (coarseChunk28 ++ (coarseChunk29 ++ (coarseChunk30 ++ (coarseChunk31 ++ (coarseChunk32 ++ (coarseChunk33 ++ (coarseChunk34 ++ (coarseChunk35 ++ (coarseChunk36 ++ (coarseChunk37 ++ (coarseChunk38 ++ (coarseChunk39 ++ (coarseChunk40 ++ (coarseChunk41 ++ (coarseChunk42 ++ (coarseChunk43 ++ (coarseChunk44 ++ (coarseChunk45 ++ (coarseChunk46 ++ (coarseChunk47 ++ (coarseChunk48 ++ (coarseChunk49 ++ (coarseChunk50)))))))))))))))))))))))))))))))))))))))))))))))))

theorem fps_ok : ∀ p ∈ fps, fineChk fG p = true :=
  List.forall_mem_append.mpr ⟨fineChunk01_ok, List.forall_mem_append.mpr ⟨fineChunk02_ok, List.forall_mem_append.mpr ⟨fineChunk03_ok, List.forall_mem_append.mpr ⟨fineChunk04_ok, List.forall_mem_append.mpr ⟨fineChunk05_ok, List.forall_mem_append.mpr ⟨fineChunk06_ok, List.forall_mem_append.mpr ⟨fineChunk07_ok, List.forall_mem_append.mpr ⟨fineChunk08_ok, List.forall_mem_append.mpr ⟨fineChunk09_ok, List.forall_mem_append.mpr ⟨fineChunk10_ok, List.forall_mem_append.mpr ⟨fineChunk11_ok, List.forall_mem_append.mpr ⟨fineChunk12_ok, List.forall_mem_append.mpr ⟨fineChunk13_ok, List.forall_mem_append.mpr ⟨fineChunk14_ok, List.forall_mem_append.mpr ⟨fineChunk15_ok, List.forall_mem_append.mpr ⟨fineChunk16_ok, List.forall_mem_append.mpr ⟨fineChunk17_ok, List.forall_mem_append.mpr ⟨fineChunk18_ok, List.forall_mem_append.mpr ⟨fineChunk19_ok, List.forall_mem_append.mpr ⟨fineChunk20_ok, List.forall_mem_append.mpr ⟨fineChunk21_ok, List.forall_mem_append.mpr ⟨fineChunk22_ok, List.forall_mem_append.mpr ⟨fineChunk23_ok, List.forall_mem_append.mpr ⟨fineChunk24_ok, List.forall_mem_append.mpr ⟨fineChunk25_ok, List.forall_mem_append.mpr ⟨fineChunk26_ok, List.forall_mem_append.mpr ⟨fineChunk27_ok, List.forall_mem_append.mpr ⟨fineChunk28_ok, List.forall_mem_append.mpr ⟨fineChunk29_ok, List.forall_mem_append.mpr ⟨fineChunk30_ok, List.forall_mem_append.mpr ⟨fineChunk31_ok, List.forall_mem_append.mpr ⟨fineChunk32_ok, List.forall_mem_append.mpr ⟨fineChunk33_ok, List.forall_mem_append.mpr ⟨fineChunk34_ok, List.forall_mem_append.mpr ⟨fineChunk35_ok, List.forall_mem_append.mpr ⟨fineChunk36_ok, List.forall_mem_append.mpr ⟨fineChunk37_ok, List.forall_mem_append.mpr ⟨fineChunk38_ok, List.forall_mem_append.mpr ⟨fineChunk39_ok, List.forall_mem_append.mpr ⟨fineChunk40_ok, List.forall_mem_append.mpr ⟨fineChunk41_ok, List.forall_mem_append.mpr ⟨fineChunk42_ok, List.forall_mem_append.mpr ⟨fineChunk43_ok, List.forall_mem_append.mpr ⟨fineChunk44_ok, List.forall_mem_append.mpr ⟨fineChunk45_ok, List.forall_mem_append.mpr ⟨fineChunk46_ok, List.forall_mem_append.mpr ⟨fineChunk47_ok, List.forall_mem_append.mpr ⟨fineChunk48_ok, List.forall_mem_append.mpr ⟨fineChunk49_ok, fineChunk50_ok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem cells_ok : ∀ p ∈ cells, coarseChk cD cLogs cBs cBbn cBbd cM p = true :=
  List.forall_mem_append.mpr ⟨coarseChunk01_ok, List.forall_mem_append.mpr ⟨coarseChunk02_ok, List.forall_mem_append.mpr ⟨coarseChunk03_ok, List.forall_mem_append.mpr ⟨coarseChunk04_ok, List.forall_mem_append.mpr ⟨coarseChunk05_ok, List.forall_mem_append.mpr ⟨coarseChunk06_ok, List.forall_mem_append.mpr ⟨coarseChunk07_ok, List.forall_mem_append.mpr ⟨coarseChunk08_ok, List.forall_mem_append.mpr ⟨coarseChunk09_ok, List.forall_mem_append.mpr ⟨coarseChunk10_ok, List.forall_mem_append.mpr ⟨coarseChunk11_ok, List.forall_mem_append.mpr ⟨coarseChunk12_ok, List.forall_mem_append.mpr ⟨coarseChunk13_ok, List.forall_mem_append.mpr ⟨coarseChunk14_ok, List.forall_mem_append.mpr ⟨coarseChunk15_ok, List.forall_mem_append.mpr ⟨coarseChunk16_ok, List.forall_mem_append.mpr ⟨coarseChunk17_ok, List.forall_mem_append.mpr ⟨coarseChunk18_ok, List.forall_mem_append.mpr ⟨coarseChunk19_ok, List.forall_mem_append.mpr ⟨coarseChunk20_ok, List.forall_mem_append.mpr ⟨coarseChunk21_ok, List.forall_mem_append.mpr ⟨coarseChunk22_ok, List.forall_mem_append.mpr ⟨coarseChunk23_ok, List.forall_mem_append.mpr ⟨coarseChunk24_ok, List.forall_mem_append.mpr ⟨coarseChunk25_ok, List.forall_mem_append.mpr ⟨coarseChunk26_ok, List.forall_mem_append.mpr ⟨coarseChunk27_ok, List.forall_mem_append.mpr ⟨coarseChunk28_ok, List.forall_mem_append.mpr ⟨coarseChunk29_ok, List.forall_mem_append.mpr ⟨coarseChunk30_ok, List.forall_mem_append.mpr ⟨coarseChunk31_ok, List.forall_mem_append.mpr ⟨coarseChunk32_ok, List.forall_mem_append.mpr ⟨coarseChunk33_ok, List.forall_mem_append.mpr ⟨coarseChunk34_ok, List.forall_mem_append.mpr ⟨coarseChunk35_ok, List.forall_mem_append.mpr ⟨coarseChunk36_ok, List.forall_mem_append.mpr ⟨coarseChunk37_ok, List.forall_mem_append.mpr ⟨coarseChunk38_ok, List.forall_mem_append.mpr ⟨coarseChunk39_ok, List.forall_mem_append.mpr ⟨coarseChunk40_ok, List.forall_mem_append.mpr ⟨coarseChunk41_ok, List.forall_mem_append.mpr ⟨coarseChunk42_ok, List.forall_mem_append.mpr ⟨coarseChunk43_ok, List.forall_mem_append.mpr ⟨coarseChunk44_ok, List.forall_mem_append.mpr ⟨coarseChunk45_ok, List.forall_mem_append.mpr ⟨coarseChunk46_ok, List.forall_mem_append.mpr ⟨coarseChunk47_ok, List.forall_mem_append.mpr ⟨coarseChunk48_ok, List.forall_mem_append.mpr ⟨coarseChunk49_ok, coarseChunk50_ok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem link_ok : cells.all (linkChk fG.Td fG.Dl (fps.map FP.Tn)) = true := by decide +kernel

theorem glue_ok : glueChk fG fps cells (-1, 16) 109 100 = true := by decide +kernel

end MertensDisproof.Cert

namespace MertensDisproof

open Cert

/-- `|M(x)| > 1.09 √x` for arbitrarily large `x`, where `M` is the Mertens function. -/
theorem mertens_large (X : ℝ) : ∃ x : ℝ, X < x ∧ (109 / 100 : ℝ) * √x < |(mertens x : ℝ)| := by
  obtain ⟨x, hx, h⟩ := mertens_large_of_cert (logsChk_sound fLogs_ok) (bernChk_sound fBern_ok).1
    (bernChk_sound fBern_ok).2.2 (logsChk_sound cLogs_ok) (bernChk_sound cBern_ok).1
    (bernChk_sound cBern_ok).2.2 fps_ok cells_ok (fun c hc => List.all_eq_true.mp link_ok c hc)
    glue_ok X
  refine ⟨x, hx, ?_⟩
  norm_num at h ⊢
  exact h

/-- The Mertens conjecture `|M(x)| < √x` for all `x > 1` is false. -/
theorem mertensConjecture_false : ¬ MertensConjecture := by
  intro hM
  obtain ⟨x, hx, h⟩ := mertens_large 1
  have h1 := hM x hx
  have h2 : (0 : ℝ) ≤ √x := Real.sqrt_nonneg x
  nlinarith

end MertensDisproof

namespace MertensDisproof.Cert

end MertensDisproof.Cert
