import BlockTower.BlockTowerMain

/-!
# Fidelity checks and negative controls

* The certificate checker does **not** exclude the published single-tower placements
  just below the cutoffs: shield one at `N = 21`, shield two at `N = 35`, shield three
  at `N = 51` (`checkN … = false`).  (Non-vacuity of the scalar system itself at those
  placements is checked outside Lean, by an exact-rational LP at 60-digit loads.)
* Corrupted certificates are rejected.
* The competitors at `N = 32, 51, 52, 60` are admissible with exact scores inside the
  intervals printed in Table 1 of Jung (Zenodo 10.5281/zenodo.25078492), so the scalar
  optimum is at least the printed lower endpoint.
-/

namespace BlockTower

def comp21 : List ℚ := [0, 125119331289/100000000000, 78274235311/25000000000, 1119575935961/200000000000, 4315136448439/500000000000, 2442869134373/200000000000, 8170086583219/500000000000, 21]
def ms21 : List ℚ := [2, 1880141415913/1000000000000, 753832308971/500000000000, 339638440241/250000000000, 128780199883/100000000000, 125119331289/100000000000, 1231458406403/1000000000000, 610377722519/500000000000, 151893536737/125000000000, 151564611811/125000000000, 75728685927/62500000000, 1211866014959/1000000000000]
def ms52bad : List ℚ := [2, 2, 1833866107721/1000000000000, 195859880901/125000000000, 1434752833511/1000000000000, 680605572191/500000000000, 658571127783/500000000000, 1289396250073/1000000000000, 1271320125101/1000000000000, 1259263357239/1000000000000, 13/10, 1245521341499/1000000000000, 310427412653/250000000000, 1239122314281/1000000000000, 154674631371/125000000000, 1236285645001/1000000000000, 308903745697/250000000000, 123526249611/100000000000]

theorem control21_shield1 : checkN 21 1 comp21 ms21 = false := by decide +kernel
theorem control35_shield2 : checkN 35 2 comp35 ms35 = false := by decide +kernel
theorem control51_shield3 : checkN 51 1000000 comp51 ms51 = false := by decide +kernel
theorem control52_badHint : checkN 52 1000000 comp52 ms52bad = false := by decide +kernel
theorem control52_badComp :
    checkN 52 1000000 (comp52.set (comp52.length - 1) 51) ms52 = false := by decide +kernel
theorem control52_shortHints : checkN 52 1000000 comp52 ms52.dropLast = false := by
  decide +kernel

/-- An admissible competitor bounds the optimum from below. -/
theorem optimal_ge_comp {N : ℕ} {comp : List ℚ} (h : compOK N comp = true) {k : ℕ}
    {t : ℕ → ℝ} (ht : Optimal N k t) : ((compScore comp : ℚ) : ℝ) ≤ score k t := by
  obtain ⟨hadm, hsc⟩ := compOK_sound h
  rw [← hsc]; exact ht.2 _ _ hadm

theorem table1_32 : compOK 32 comp32 = true ∧ comp32.length - 1 = 9 ∧
    (270336 / 100000 : ℚ) ≤ compScore comp32 ∧ compScore comp32 ≤ 270337 / 100000 := by
  decide +kernel
theorem table1_51 : compOK 51 comp51 = true ∧ comp51.length - 1 = 12 ∧
    (310065 / 100000 : ℚ) ≤ compScore comp51 ∧ compScore comp51 ≤ 310066 / 100000 := by
  decide +kernel
theorem table1_52 : compOK 52 comp52 = true ∧ comp52.length - 1 = 12 ∧
    (311759 / 100000 : ℚ) ≤ compScore comp52 ∧ compScore comp52 ≤ 311760 / 100000 := by
  decide +kernel
theorem table1_60 : compOK 60 comp60 = true ∧ comp60.length - 1 = 13 ∧
    (324259 / 100000 : ℚ) ≤ compScore comp60 ∧ compScore comp60 ≤ 324260 / 100000 := by
  decide +kernel

end BlockTower
