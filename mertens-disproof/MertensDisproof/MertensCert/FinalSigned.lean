module

public import MertensDisproof.MertensCert.Final
public import MertensDisproof.MertensCert.FineN01
public import MertensDisproof.MertensCert.FineN02
public import MertensDisproof.MertensCert.FineN03
public import MertensDisproof.MertensCert.FineN04
public import MertensDisproof.MertensCert.FineN05
public import MertensDisproof.MertensCert.FineN06
public import MertensDisproof.MertensCert.FineN07
public import MertensDisproof.MertensCert.FineN08
public import MertensDisproof.MertensCert.FineN09
public import MertensDisproof.MertensCert.FineN10
public import MertensDisproof.MertensCert.FineN11
public import MertensDisproof.MertensCert.FineN12
public import MertensDisproof.MertensCert.FineN13
public import MertensDisproof.MertensCert.FineN14
public import MertensDisproof.MertensCert.FineN15
public import MertensDisproof.MertensCert.FineN16
public import MertensDisproof.MertensCert.FineN17
public import MertensDisproof.MertensCert.FineN18
public import MertensDisproof.MertensCert.FineN19
public import MertensDisproof.MertensCert.FineN20
public import MertensDisproof.MertensCert.FineN21
public import MertensDisproof.MertensCert.FineN22
public import MertensDisproof.MertensCert.FineN23
public import MertensDisproof.MertensCert.FineN24
public import MertensDisproof.MertensCert.FineN25
public import MertensDisproof.MertensCert.FineN26
public import MertensDisproof.MertensCert.FineN27
public import MertensDisproof.MertensCert.FineN28
public import MertensDisproof.MertensCert.FineN29
public import MertensDisproof.MertensCert.FineN30
public import MertensDisproof.MertensCert.FineN31
public import MertensDisproof.MertensCert.FineN32
public import MertensDisproof.MertensCert.FineN33
public import MertensDisproof.MertensCert.FineN34
public import MertensDisproof.MertensCert.FineN35
public import MertensDisproof.MertensCert.FineN36
public import MertensDisproof.MertensCert.FineN37
public import MertensDisproof.MertensCert.FineN38
public import MertensDisproof.MertensCert.FineN39
public import MertensDisproof.MertensCert.FineN40
public import MertensDisproof.MertensCert.FineN41
public import MertensDisproof.MertensCert.FineN42
public import MertensDisproof.MertensCert.FineN43
public import MertensDisproof.MertensCert.FineN44
public import MertensDisproof.MertensCert.FineN45
public import MertensDisproof.MertensCert.FineN46
public import MertensDisproof.MertensCert.FineN47
public import MertensDisproof.MertensCert.FineN48
public import MertensDisproof.MertensCert.FineN49
public import MertensDisproof.MertensCert.FineN50

@[expose] public section

/-! The theorem of Odlyzko and te Riele (1985) in its signed form: assembly of the kernel-checked
certificates for the two witnesses.  Generated file. -/

namespace MertensDisproof.Cert

open MertensDisproof

/-- The two-sided fine cells at `y₋`, one for each of the first 500 zeros. -/
def fpsN : List (FP × ℤ) := fineNChunk01 ++ (fineNChunk02 ++ (fineNChunk03 ++ (fineNChunk04 ++ (fineNChunk05 ++ (fineNChunk06 ++ (fineNChunk07 ++ (fineNChunk08 ++ (fineNChunk09 ++ (fineNChunk10 ++ (fineNChunk11 ++ (fineNChunk12 ++ (fineNChunk13 ++ (fineNChunk14 ++ (fineNChunk15 ++ (fineNChunk16 ++ (fineNChunk17 ++ (fineNChunk18 ++ (fineNChunk19 ++ (fineNChunk20 ++ (fineNChunk21 ++ (fineNChunk22 ++ (fineNChunk23 ++ (fineNChunk24 ++ (fineNChunk25 ++ (fineNChunk26 ++ (fineNChunk27 ++ (fineNChunk28 ++ (fineNChunk29 ++ (fineNChunk30 ++ (fineNChunk31 ++ (fineNChunk32 ++ (fineNChunk33 ++ (fineNChunk34 ++ (fineNChunk35 ++ (fineNChunk36 ++ (fineNChunk37 ++ (fineNChunk38 ++ (fineNChunk39 ++ (fineNChunk40 ++ (fineNChunk41 ++ (fineNChunk42 ++ (fineNChunk43 ++ (fineNChunk44 ++ (fineNChunk45 ++ (fineNChunk46 ++ (fineNChunk47 ++ (fineNChunk48 ++ (fineNChunk49 ++ (fineNChunk50)))))))))))))))))))))))))))))))))))))))))))))))))

theorem fpsN_ok : ∀ q ∈ fpsN, fineChkB fGn q.1 q.2 = true :=
  List.forall_mem_append.mpr ⟨fineNChunk01_ok, List.forall_mem_append.mpr ⟨fineNChunk02_ok, List.forall_mem_append.mpr ⟨fineNChunk03_ok, List.forall_mem_append.mpr ⟨fineNChunk04_ok, List.forall_mem_append.mpr ⟨fineNChunk05_ok, List.forall_mem_append.mpr ⟨fineNChunk06_ok, List.forall_mem_append.mpr ⟨fineNChunk07_ok, List.forall_mem_append.mpr ⟨fineNChunk08_ok, List.forall_mem_append.mpr ⟨fineNChunk09_ok, List.forall_mem_append.mpr ⟨fineNChunk10_ok, List.forall_mem_append.mpr ⟨fineNChunk11_ok, List.forall_mem_append.mpr ⟨fineNChunk12_ok, List.forall_mem_append.mpr ⟨fineNChunk13_ok, List.forall_mem_append.mpr ⟨fineNChunk14_ok, List.forall_mem_append.mpr ⟨fineNChunk15_ok, List.forall_mem_append.mpr ⟨fineNChunk16_ok, List.forall_mem_append.mpr ⟨fineNChunk17_ok, List.forall_mem_append.mpr ⟨fineNChunk18_ok, List.forall_mem_append.mpr ⟨fineNChunk19_ok, List.forall_mem_append.mpr ⟨fineNChunk20_ok, List.forall_mem_append.mpr ⟨fineNChunk21_ok, List.forall_mem_append.mpr ⟨fineNChunk22_ok, List.forall_mem_append.mpr ⟨fineNChunk23_ok, List.forall_mem_append.mpr ⟨fineNChunk24_ok, List.forall_mem_append.mpr ⟨fineNChunk25_ok, List.forall_mem_append.mpr ⟨fineNChunk26_ok, List.forall_mem_append.mpr ⟨fineNChunk27_ok, List.forall_mem_append.mpr ⟨fineNChunk28_ok, List.forall_mem_append.mpr ⟨fineNChunk29_ok, List.forall_mem_append.mpr ⟨fineNChunk30_ok, List.forall_mem_append.mpr ⟨fineNChunk31_ok, List.forall_mem_append.mpr ⟨fineNChunk32_ok, List.forall_mem_append.mpr ⟨fineNChunk33_ok, List.forall_mem_append.mpr ⟨fineNChunk34_ok, List.forall_mem_append.mpr ⟨fineNChunk35_ok, List.forall_mem_append.mpr ⟨fineNChunk36_ok, List.forall_mem_append.mpr ⟨fineNChunk37_ok, List.forall_mem_append.mpr ⟨fineNChunk38_ok, List.forall_mem_append.mpr ⟨fineNChunk39_ok, List.forall_mem_append.mpr ⟨fineNChunk40_ok, List.forall_mem_append.mpr ⟨fineNChunk41_ok, List.forall_mem_append.mpr ⟨fineNChunk42_ok, List.forall_mem_append.mpr ⟨fineNChunk43_ok, List.forall_mem_append.mpr ⟨fineNChunk44_ok, List.forall_mem_append.mpr ⟨fineNChunk45_ok, List.forall_mem_append.mpr ⟨fineNChunk46_ok, List.forall_mem_append.mpr ⟨fineNChunk47_ok, List.forall_mem_append.mpr ⟨fineNChunk48_ok, List.forall_mem_append.mpr ⟨fineNChunk49_ok, fineNChunk50_ok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem linkN_ok :
    cells.all (linkChk fGn.Td fGn.Dl ((fpsN.map Prod.fst).map FP.Tn)) = true := by decide +kernel

theorem glueN_ok : glueChkB fGn fpsN cells (-1, 16) 109 100 = true := by decide +kernel

end MertensDisproof.Cert

namespace MertensDisproof

open Cert Filter

/-- `M(x) > 1.09 √x` for arbitrarily large `x`. -/
theorem mertens_frequently_gt_109 :
    ∃ᶠ x : ℝ in atTop, (109 / 100 : ℝ) * √x < (mertens x : ℝ) := by
  have h := mertens_frequently_gt_of_cert (logsChk_sound fLogs_ok) (bernChk_sound fBern_ok).1
    (bernChk_sound fBern_ok).2.2 (logsChk_sound cLogs_ok) (bernChk_sound cBern_ok).1
    (bernChk_sound cBern_ok).2.2 fps_ok cells_ok (fun c hc => List.all_eq_true.mp link_ok c hc)
    glue_ok
  simpa only [Nat.cast_ofNat] using h

/-- `M(x) < -1.09 √x` for arbitrarily large `x`. -/
theorem mertens_frequently_lt_109 :
    ∃ᶠ x : ℝ in atTop, (mertens x : ℝ) < -(109 / 100 : ℝ) * √x := by
  have h := mertens_frequently_lt_of_cert (g := fGn) (logsChk_sound fLogs_ok)
    (bernChk_sound fBern_ok).1 (bernChk_sound fBern_ok).2.2 (logsChk_sound cLogs_ok)
    (bernChk_sound cBern_ok).1 (bernChk_sound cBern_ok).2.2 fpsN_ok cells_ok
    (fun c hc => List.all_eq_true.mp linkN_ok c hc) glueN_ok
  simpa only [Nat.cast_ofNat] using h

/-- **Odlyzko–te Riele (1985)**, in the form `limsup M(x)/√x > 1.06` and `liminf M(x)/√x < -1.009`:
there are `c > 1.06` with `M(x) > c √x` for arbitrarily large `x`, and `c < -1.009` with
`M(x) < c √x` for arbitrarily large `x`. -/
theorem odlyzko_te_riele :
    (∃ c > (1.06 : ℝ), ∃ᶠ x : ℝ in atTop, c * √x < (mertens x : ℝ)) ∧
      ∃ c < (-1.009 : ℝ), ∃ᶠ x : ℝ in atTop, (mertens x : ℝ) < c * √x :=
  ⟨⟨109 / 100, by norm_num, mertens_frequently_gt_109⟩,
    ⟨-(109 / 100), by norm_num, mertens_frequently_lt_109⟩⟩

end MertensDisproof

namespace MertensDisproof.Cert

end MertensDisproof.Cert
