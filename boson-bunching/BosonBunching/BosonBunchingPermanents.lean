import BosonBunching.BosonBunchingGlynn
import BosonBunching.BosonBunchingChunkA00
import BosonBunching.BosonBunchingChunkA01
import BosonBunching.BosonBunchingChunkA02
import BosonBunching.BosonBunchingChunkA03
import BosonBunching.BosonBunchingChunkA04
import BosonBunching.BosonBunchingChunkA05
import BosonBunching.BosonBunchingChunkA06
import BosonBunching.BosonBunchingChunkA07
import BosonBunching.BosonBunchingChunkA08
import BosonBunching.BosonBunchingChunkA09
import BosonBunching.BosonBunchingChunkA10
import BosonBunching.BosonBunchingChunkA11
import BosonBunching.BosonBunchingChunkA12
import BosonBunching.BosonBunchingChunkA13
import BosonBunching.BosonBunchingChunkA14
import BosonBunching.BosonBunchingChunkA15
import BosonBunching.BosonBunchingChunkA16
import BosonBunching.BosonBunchingChunkA17
import BosonBunching.BosonBunchingChunkA18
import BosonBunching.BosonBunchingChunkA19
import BosonBunching.BosonBunchingChunkA20
import BosonBunching.BosonBunchingChunkA21
import BosonBunching.BosonBunchingChunkA22
import BosonBunching.BosonBunchingChunkA23
import BosonBunching.BosonBunchingChunkA24
import BosonBunching.BosonBunchingChunkA25
import BosonBunching.BosonBunchingChunkA26
import BosonBunching.BosonBunchingChunkA27
import BosonBunching.BosonBunchingChunkA28
import BosonBunching.BosonBunchingChunkA29
import BosonBunching.BosonBunchingChunkA30
import BosonBunching.BosonBunchingChunkA31
import BosonBunching.BosonBunchingChunkM00
import BosonBunching.BosonBunchingChunkM01
import BosonBunching.BosonBunchingChunkM02
import BosonBunching.BosonBunchingChunkM03
import BosonBunching.BosonBunchingChunkM04
import BosonBunching.BosonBunchingChunkM05
import BosonBunching.BosonBunchingChunkM06
import BosonBunching.BosonBunchingChunkM07
import BosonBunching.BosonBunchingChunkM08
import BosonBunching.BosonBunchingChunkM09
import BosonBunching.BosonBunchingChunkM10
import BosonBunching.BosonBunchingChunkM11
import BosonBunching.BosonBunchingChunkM12
import BosonBunching.BosonBunchingChunkM13
import BosonBunching.BosonBunchingChunkM14
import BosonBunching.BosonBunchingChunkM15
import BosonBunching.BosonBunchingChunkM16
import BosonBunching.BosonBunchingChunkM17
import BosonBunching.BosonBunchingChunkM18
import BosonBunching.BosonBunchingChunkM19
import BosonBunching.BosonBunchingChunkM20
import BosonBunching.BosonBunchingChunkM21
import BosonBunching.BosonBunchingChunkM22
import BosonBunching.BosonBunchingChunkM23
import BosonBunching.BosonBunchingChunkM24
import BosonBunching.BosonBunchingChunkM25
import BosonBunching.BosonBunchingChunkM26
import BosonBunching.BosonBunchingChunkM27
import BosonBunching.BosonBunchingChunkM28
import BosonBunching.BosonBunchingChunkM29
import BosonBunching.BosonBunchingChunkM30
import BosonBunching.BosonBunchingChunkM31

/-!
# The two permanents of the witness, exactly

`permanent_Ae`: `perm (57 H) = 13589411670045388800` and `permanent_Me`:
`perm (114 (H ⊙ S)) = 446960524398207318005760`, as complex numbers, where the matrices are the
`ω`-evaluations of `Ae` and `Me` (`BosonBunchingEisenstein`). Both come from the Glynn recursion
`gly` (`2^15 · perm`), split after the first five rows into 32 subtrees whose values are
checked by `decide +kernel` in the modules `BosonBunchingChunkA00` … `BosonBunchingChunkM31`;
the assembly below re-checks in the kernel that the 32 subtree start vectors are exactly the
ones the recursion reaches and that the signed sum of the subtree values is the total.
-/

namespace BosonBunching

open Matrix

/-- Subtree table for `A`. -/
def tableA : List (List E × E) :=
  [(colA00, valA00),
   (colA01, valA01),
   (colA02, valA02),
   (colA03, valA03),
   (colA04, valA04),
   (colA05, valA05),
   (colA06, valA06),
   (colA07, valA07),
   (colA08, valA08),
   (colA09, valA09),
   (colA10, valA10),
   (colA11, valA11),
   (colA12, valA12),
   (colA13, valA13),
   (colA14, valA14),
   (colA15, valA15),
   (colA16, valA16),
   (colA17, valA17),
   (colA18, valA18),
   (colA19, valA19),
   (colA20, valA20),
   (colA21, valA21),
   (colA22, valA22),
   (colA23, valA23),
   (colA24, valA24),
   (colA25, valA25),
   (colA26, valA26),
   (colA27, valA27),
   (colA28, valA28),
   (colA29, valA29),
   (colA30, valA30),
   (colA31, valA31)]

theorem tableA_spec : ∀ p ∈ tableA, gly restA p.1 = p.2 := by
  simp only [tableA, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨chunkA00, chunkA01, chunkA02, chunkA03, chunkA04, chunkA05, chunkA06, chunkA07, chunkA08, chunkA09, chunkA10, chunkA11, chunkA12, chunkA13, chunkA14, chunkA15, chunkA16, chunkA17, chunkA18, chunkA19, chunkA20, chunkA21, chunkA22, chunkA23, chunkA24, chunkA25, chunkA26, chunkA27, chunkA28, chunkA29, chunkA30, chunkA31⟩

theorem glyA_assembled :
    glyWith (tableLeaf tableA) preA zero15 = (445297841604047300198400, 0) ∧
      ∀ c ∈ reach preA zero15, c ∈ tableA.map Prod.fst := by
  decide +kernel

theorem gly_rowsOf_Ae : gly (rowsOf Ae) zero15 = (445297841604047300198400, 0) := by
  rw [rowsOf_Ae, ← glyWith_eq (tableLeaf tableA) restA preA zero15
    (fun c hc => tableLeaf_eq tableA restA tableA_spec c (glyA_assembled.2 c hc))]
  exact glyA_assembled.1

/-- The exact permanent. -/
theorem permanent_Ae :
    (Matrix.of fun (i j : Fin 15) => toC (Ae i j)).permanent = (13589411670045388800 : ℂ) := by
  have h := gly_rowsOf (Ae)
  rw [gly_rowsOf_Ae] at h
  have h2 : toC ((445297841604047300198400 : Int), (0 : Int)) = (2 : ℂ) ^ 15 * (13589411670045388800 : ℂ) := by
    simp only [toC]; push_cast; norm_num
  rw [h2] at h
  exact (mul_left_cancel₀ (pow_ne_zero 15 two_ne_zero) h).symm

/-- Subtree table for `M`. -/
def tableM : List (List E × E) :=
  [(colM00, valM00),
   (colM01, valM01),
   (colM02, valM02),
   (colM03, valM03),
   (colM04, valM04),
   (colM05, valM05),
   (colM06, valM06),
   (colM07, valM07),
   (colM08, valM08),
   (colM09, valM09),
   (colM10, valM10),
   (colM11, valM11),
   (colM12, valM12),
   (colM13, valM13),
   (colM14, valM14),
   (colM15, valM15),
   (colM16, valM16),
   (colM17, valM17),
   (colM18, valM18),
   (colM19, valM19),
   (colM20, valM20),
   (colM21, valM21),
   (colM22, valM22),
   (colM23, valM23),
   (colM24, valM24),
   (colM25, valM25),
   (colM26, valM26),
   (colM27, valM27),
   (colM28, valM28),
   (colM29, valM29),
   (colM30, valM30),
   (colM31, valM31)]

theorem tableM_spec : ∀ p ∈ tableM, gly restM p.1 = p.2 := by
  simp only [tableM, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨chunkM00, chunkM01, chunkM02, chunkM03, chunkM04, chunkM05, chunkM06, chunkM07, chunkM08, chunkM09, chunkM10, chunkM11, chunkM12, chunkM13, chunkM14, chunkM15, chunkM16, chunkM17, chunkM18, chunkM19, chunkM20, chunkM21, chunkM22, chunkM23, chunkM24, chunkM25, chunkM26, chunkM27, chunkM28, chunkM29, chunkM30, chunkM31⟩

theorem glyM_assembled :
    glyWith (tableLeaf tableM) preM zero15 = (14646002463480457396412743680, 0) ∧
      ∀ c ∈ reach preM zero15, c ∈ tableM.map Prod.fst := by
  decide +kernel

theorem gly_rowsOf_Me : gly (rowsOf Me) zero15 = (14646002463480457396412743680, 0) := by
  rw [rowsOf_Me, ← glyWith_eq (tableLeaf tableM) restM preM zero15
    (fun c hc => tableLeaf_eq tableM restM tableM_spec c (glyM_assembled.2 c hc))]
  exact glyM_assembled.1

/-- The exact permanent. -/
theorem permanent_Me :
    (Matrix.of fun (i j : Fin 15) => toC (Me i j)).permanent = (446960524398207318005760 : ℂ) := by
  have h := gly_rowsOf (Me)
  rw [gly_rowsOf_Me] at h
  have h2 : toC ((14646002463480457396412743680 : Int), (0 : Int)) = (2 : ℂ) ^ 15 * (446960524398207318005760 : ℂ) := by
    simp only [toC]; push_cast; norm_num
  rw [h2] at h
  exact (mul_left_cancel₀ (pow_ne_zero 15 two_ne_zero) h).symm

end BosonBunching
