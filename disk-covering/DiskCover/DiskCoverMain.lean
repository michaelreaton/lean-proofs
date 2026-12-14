import DiskCover.DiskCoverReduce
import DiskCover.DiskCoverQT
import DiskCover.DiskCoverSearch
import DiskCover.DiskCoverTrees0
import DiskCover.DiskCoverTrees1
import DiskCover.DiskCoverTrees2
import DiskCover.DiskCoverTrees3
import DiskCover.DiskCoverTrees4
import DiskCover.DiskCoverTrees5
import DiskCover.DiskCoverTrees6
import DiskCover.DiskCoverTrees7
import DiskCover.DiskCoverTrees8
import DiskCover.DiskCoverTrees9

/-!
# Forty-two points that disjoint unit disks cannot cover

The statements are in `DiskCoverStatement`.  This file assembles the kernel checks
(`DiskCoverQT`, `DiskCoverSearch`, `DiskCoverTrees*`, `DiskCoverTables`) into a `Certified`
certificate and derives every statement.
-/

namespace DiskCover
set_option Elab.async false

/-- All local trees. -/
def treesAll : List (ℕ × List ℕ) :=
  trees0 ++ trees1 ++ trees2 ++ trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9

theorem tupKeys_ok : tup.keys = treesAll.map (·.1) := by decide +kernel

theorem treesAll_ok : ∀ p ∈ treesAll, entOk tab ptT tup p = true := by
  intro p hp
  simp only [treesAll, List.mem_append] at hp
  rcases hp with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact List.all_eq_true.1 trees0_ok p h
  · exact List.all_eq_true.1 trees1_ok p h
  · exact List.all_eq_true.1 trees2_ok p h
  · exact List.all_eq_true.1 trees3_ok p h
  · exact List.all_eq_true.1 trees4_ok p h
  · exact List.all_eq_true.1 trees5_ok p h
  · exact List.all_eq_true.1 trees6_ok p h
  · exact List.all_eq_true.1 trees7_ok p h
  · exact List.all_eq_true.1 trees8_ok p h
  · exact List.all_eq_true.1 trees9_ok p h

/-- The whole certificate. -/
theorem certified : Certified tab supp tup ptT und0 nMasks treesAll stream where
  hqt := qt_ok
  hund := by
    intro e he
    have h := List.all_eq_true.1 und_ok e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨h.1, h.2⟩
  hundAll := by
    intro j hj
    have h := List.all_eq_true.1 undAll_ok j (List.mem_range.2 hj)
    simpa using h
  hptRange := by
    intro j hj
    have h := List.all_eq_true.1 ptRange_ok j (List.mem_range.2 hj)
    split at h
    · rename_i x y hxy
      simp only [decide_eq_true_eq] at h
      exact ⟨x, y, hxy, h⟩
    · exact absurd h (by simp)
  hkeys := keys_ok
  hsupp := supp_ok
  hrecs := recs_ok
  htupKeys := tupKeys_ok
  htrees := treesAll_ok
  hsearch := by rw [nMasks_eq]; exact search_ok

/-- **Main theorem.**  Every assignment of centres to the 42 points whose distinct values are at
least 2 apart leaves some point at distance more than 1 from its centre. -/
theorem noSeparatedAssignment : NoSeparatedAssignment := noSep_of_cert certified

/-- No family of closed unit disks with pairwise disjoint interiors covers the 42 points. -/
theorem notCoverableClosed : NotCoverableClosed.{u} :=
  notCoverableClosed_of_noSep noSeparatedAssignment

/-- No family of pairwise disjoint open unit disks covers the 42 points. -/
theorem notCoverableOpen : NotCoverableOpen.{u} :=
  notCoverableOpen_of_closed notCoverableClosed

/-- The 42 points are not coverable in the source's sense. -/
theorem not_coverable : ¬ Coverable (Set.range P) := not_coverable_of_open notCoverableOpen

/-- σ ≤ 41. -/
theorem sigmaAtMost41 : SigmaAtMost41 := sigma_of_open not_coverable

/-- σ ≤ 41, supremum form. -/
theorem sigmaSSupAtMost41 : SigmaSSupAtMost41 := sigmaSSup_of_sigma sigmaAtMost41

end DiskCover
