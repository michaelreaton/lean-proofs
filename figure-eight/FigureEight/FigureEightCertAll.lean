import FigureEight.FigureEightCertDerived
import FigureEight.FigureEightCertTail
import FigureEight.FigureEightCertBounds
import FigureEight.FigureEightCertFinal
import FigureEight.FigureEightCertB01
import FigureEight.FigureEightCertB02
import FigureEight.FigureEightCertB03
import FigureEight.FigureEightCertB04
import FigureEight.FigureEightCertB05
import FigureEight.FigureEightCertB06
import FigureEight.FigureEightCertB07
import FigureEight.FigureEightCertB08
import FigureEight.FigureEightCertB09
import FigureEight.FigureEightCertB10
import FigureEight.FigureEightCertB11
import FigureEight.FigureEightCertB12
import FigureEight.FigureEightCertB13
import FigureEight.FigureEightCertB14
import FigureEight.FigureEightCertR01
import FigureEight.FigureEightCertR02
import FigureEight.FigureEightCertR03
import FigureEight.FigureEightCertR04
import FigureEight.FigureEightCertR05
import FigureEight.FigureEightCertR06
import FigureEight.FigureEightCertR07
import FigureEight.FigureEightCertR08
import FigureEight.FigureEightCertR09
import FigureEight.FigureEightCertR10
import FigureEight.FigureEightCertR11
import FigureEight.FigureEightCertR12
import FigureEight.FigureEightCertR13
import FigureEight.FigureEightCertR14

/-!
# The certificate passes all checks

Assembles the kernel-checked chunks into `Passes cert nr dr`.
-/

namespace FigureEight.Data

open FigureEight

theorem colsOK_chunk {f : ℤ → FS × FS → Bool} {j j' : ℤ} {l1 l2 : List (FS × FS)}
    (h1 : colsOK f j l1 = true) (hj : j + l1.length = j') (h2 : colsOK f j' l2 = true) :
    colsOK f j (l1 ++ l2) = true := by
  rw [colsOK_append, h1, hj, h2]; rfl

theorem colsB01_len : colsB01.length = 3 := rfl

theorem colsB01_off : (-20 : ℤ) + colsB01.length = -17 := by rw [colsB01_len]; rfl

theorem colsB02_len : colsB02.length = 3 := rfl

theorem colsB02_off : (-17 : ℤ) + colsB02.length = -14 := by rw [colsB02_len]; rfl

theorem colsB03_len : colsB03.length = 3 := rfl

theorem colsB03_off : (-14 : ℤ) + colsB03.length = -11 := by rw [colsB03_len]; rfl

theorem colsB04_len : colsB04.length = 3 := rfl

theorem colsB04_off : (-11 : ℤ) + colsB04.length = -8 := by rw [colsB04_len]; rfl

theorem colsB05_len : colsB05.length = 3 := rfl

theorem colsB05_off : (-8 : ℤ) + colsB05.length = -5 := by rw [colsB05_len]; rfl

theorem colsB06_len : colsB06.length = 3 := rfl

theorem colsB06_off : (-5 : ℤ) + colsB06.length = -2 := by rw [colsB06_len]; rfl

theorem colsB07_len : colsB07.length = 3 := rfl

theorem colsB07_off : (-2 : ℤ) + colsB07.length = 1 := by rw [colsB07_len]; rfl

theorem colsB08_len : colsB08.length = 3 := rfl

theorem colsB08_off : (1 : ℤ) + colsB08.length = 4 := by rw [colsB08_len]; rfl

theorem colsB09_len : colsB09.length = 3 := rfl

theorem colsB09_off : (4 : ℤ) + colsB09.length = 7 := by rw [colsB09_len]; rfl

theorem colsB10_len : colsB10.length = 3 := rfl

theorem colsB10_off : (7 : ℤ) + colsB10.length = 10 := by rw [colsB10_len]; rfl

theorem colsB11_len : colsB11.length = 3 := rfl

theorem colsB11_off : (10 : ℤ) + colsB11.length = 13 := by rw [colsB11_len]; rfl

theorem colsB12_len : colsB12.length = 3 := rfl

theorem colsB12_off : (13 : ℤ) + colsB12.length = 16 := by rw [colsB12_len]; rfl

theorem colsB13_len : colsB13.length = 3 := rfl

theorem colsB13_off : (16 : ℤ) + colsB13.length = 19 := by rw [colsB13_len]; rfl

theorem colsB_ok : colsOK (colBok cert) (-20) cert.colsB = true := by
  have e : cert.colsB = colsB01 ++ colsB02 ++ colsB03 ++ colsB04 ++ colsB05 ++ colsB06 ++ colsB07 ++ colsB08 ++ colsB09 ++ colsB10 ++ colsB11 ++ colsB12 ++ colsB13 ++ colsB14 := rfl
  rw [e]
  exact colsOK_chunk (f := colBok cert) (l1 := colsB01)
      (l2 := colsB02 ++ colsB03 ++ colsB04 ++ colsB05 ++ colsB06 ++ colsB07 ++ colsB08 ++ colsB09 ++ colsB10 ++ colsB11 ++ colsB12 ++ colsB13 ++ colsB14)
      colsB01_ok colsB01_off
      (colsOK_chunk (f := colBok cert) (l1 := colsB02)
      (l2 := colsB03 ++ colsB04 ++ colsB05 ++ colsB06 ++ colsB07 ++ colsB08 ++ colsB09 ++ colsB10 ++ colsB11 ++ colsB12 ++ colsB13 ++ colsB14)
      colsB02_ok colsB02_off
      (colsOK_chunk (f := colBok cert) (l1 := colsB03)
      (l2 := colsB04 ++ colsB05 ++ colsB06 ++ colsB07 ++ colsB08 ++ colsB09 ++ colsB10 ++ colsB11 ++ colsB12 ++ colsB13 ++ colsB14)
      colsB03_ok colsB03_off
      (colsOK_chunk (f := colBok cert) (l1 := colsB04)
      (l2 := colsB05 ++ colsB06 ++ colsB07 ++ colsB08 ++ colsB09 ++ colsB10 ++ colsB11 ++ colsB12 ++ colsB13 ++ colsB14)
      colsB04_ok colsB04_off
      (colsOK_chunk (f := colBok cert) (l1 := colsB05)
      (l2 := colsB06 ++ colsB07 ++ colsB08 ++ colsB09 ++ colsB10 ++ colsB11 ++ colsB12 ++ colsB13 ++ colsB14)
      colsB05_ok colsB05_off
      (colsOK_chunk (f := colBok cert) (l1 := colsB06)
      (l2 := colsB07 ++ colsB08 ++ colsB09 ++ colsB10 ++ colsB11 ++ colsB12 ++ colsB13 ++ colsB14)
      colsB06_ok colsB06_off
      (colsOK_chunk (f := colBok cert) (l1 := colsB07)
      (l2 := colsB08 ++ colsB09 ++ colsB10 ++ colsB11 ++ colsB12 ++ colsB13 ++ colsB14)
      colsB07_ok colsB07_off
      (colsOK_chunk (f := colBok cert) (l1 := colsB08)
      (l2 := colsB09 ++ colsB10 ++ colsB11 ++ colsB12 ++ colsB13 ++ colsB14)
      colsB08_ok colsB08_off
      (colsOK_chunk (f := colBok cert) (l1 := colsB09)
      (l2 := colsB10 ++ colsB11 ++ colsB12 ++ colsB13 ++ colsB14)
      colsB09_ok colsB09_off
      (colsOK_chunk (f := colBok cert) (l1 := colsB10)
      (l2 := colsB11 ++ colsB12 ++ colsB13 ++ colsB14)
      colsB10_ok colsB10_off
      (colsOK_chunk (f := colBok cert) (l1 := colsB11)
      (l2 := colsB12 ++ colsB13 ++ colsB14)
      colsB11_ok colsB11_off
      (colsOK_chunk (f := colBok cert) (l1 := colsB12)
      (l2 := colsB13 ++ colsB14)
      colsB12_ok colsB12_off
      (colsOK_chunk (f := colBok cert) (l1 := colsB13)
      (l2 := colsB14)
      colsB13_ok colsB13_off
      (colsB14_ok)))))))))))))

theorem colsR01_len : colsR01.length = 3 := rfl

theorem colsR01_off : (-20 : ℤ) + colsR01.length = -17 := by rw [colsR01_len]; rfl

theorem colsR02_len : colsR02.length = 3 := rfl

theorem colsR02_off : (-17 : ℤ) + colsR02.length = -14 := by rw [colsR02_len]; rfl

theorem colsR03_len : colsR03.length = 3 := rfl

theorem colsR03_off : (-14 : ℤ) + colsR03.length = -11 := by rw [colsR03_len]; rfl

theorem colsR04_len : colsR04.length = 3 := rfl

theorem colsR04_off : (-11 : ℤ) + colsR04.length = -8 := by rw [colsR04_len]; rfl

theorem colsR05_len : colsR05.length = 3 := rfl

theorem colsR05_off : (-8 : ℤ) + colsR05.length = -5 := by rw [colsR05_len]; rfl

theorem colsR06_len : colsR06.length = 3 := rfl

theorem colsR06_off : (-5 : ℤ) + colsR06.length = -2 := by rw [colsR06_len]; rfl

theorem colsR07_len : colsR07.length = 3 := rfl

theorem colsR07_off : (-2 : ℤ) + colsR07.length = 1 := by rw [colsR07_len]; rfl

theorem colsR08_len : colsR08.length = 3 := rfl

theorem colsR08_off : (1 : ℤ) + colsR08.length = 4 := by rw [colsR08_len]; rfl

theorem colsR09_len : colsR09.length = 3 := rfl

theorem colsR09_off : (4 : ℤ) + colsR09.length = 7 := by rw [colsR09_len]; rfl

theorem colsR10_len : colsR10.length = 3 := rfl

theorem colsR10_off : (7 : ℤ) + colsR10.length = 10 := by rw [colsR10_len]; rfl

theorem colsR11_len : colsR11.length = 3 := rfl

theorem colsR11_off : (10 : ℤ) + colsR11.length = 13 := by rw [colsR11_len]; rfl

theorem colsR12_len : colsR12.length = 3 := rfl

theorem colsR12_off : (13 : ℤ) + colsR12.length = 16 := by rw [colsR12_len]; rfl

theorem colsR13_len : colsR13.length = 3 := rfl

theorem colsR13_off : (16 : ℤ) + colsR13.length = 19 := by rw [colsR13_len]; rfl

theorem colsR_ok : colsOK (colRok cert) (-20) cert.colsR = true := by
  have e : cert.colsR = colsR01 ++ colsR02 ++ colsR03 ++ colsR04 ++ colsR05 ++ colsR06 ++ colsR07 ++ colsR08 ++ colsR09 ++ colsR10 ++ colsR11 ++ colsR12 ++ colsR13 ++ colsR14 := rfl
  rw [e]
  exact colsOK_chunk (f := colRok cert) (l1 := colsR01)
      (l2 := colsR02 ++ colsR03 ++ colsR04 ++ colsR05 ++ colsR06 ++ colsR07 ++ colsR08 ++ colsR09 ++ colsR10 ++ colsR11 ++ colsR12 ++ colsR13 ++ colsR14)
      colsR01_ok colsR01_off
      (colsOK_chunk (f := colRok cert) (l1 := colsR02)
      (l2 := colsR03 ++ colsR04 ++ colsR05 ++ colsR06 ++ colsR07 ++ colsR08 ++ colsR09 ++ colsR10 ++ colsR11 ++ colsR12 ++ colsR13 ++ colsR14)
      colsR02_ok colsR02_off
      (colsOK_chunk (f := colRok cert) (l1 := colsR03)
      (l2 := colsR04 ++ colsR05 ++ colsR06 ++ colsR07 ++ colsR08 ++ colsR09 ++ colsR10 ++ colsR11 ++ colsR12 ++ colsR13 ++ colsR14)
      colsR03_ok colsR03_off
      (colsOK_chunk (f := colRok cert) (l1 := colsR04)
      (l2 := colsR05 ++ colsR06 ++ colsR07 ++ colsR08 ++ colsR09 ++ colsR10 ++ colsR11 ++ colsR12 ++ colsR13 ++ colsR14)
      colsR04_ok colsR04_off
      (colsOK_chunk (f := colRok cert) (l1 := colsR05)
      (l2 := colsR06 ++ colsR07 ++ colsR08 ++ colsR09 ++ colsR10 ++ colsR11 ++ colsR12 ++ colsR13 ++ colsR14)
      colsR05_ok colsR05_off
      (colsOK_chunk (f := colRok cert) (l1 := colsR06)
      (l2 := colsR07 ++ colsR08 ++ colsR09 ++ colsR10 ++ colsR11 ++ colsR12 ++ colsR13 ++ colsR14)
      colsR06_ok colsR06_off
      (colsOK_chunk (f := colRok cert) (l1 := colsR07)
      (l2 := colsR08 ++ colsR09 ++ colsR10 ++ colsR11 ++ colsR12 ++ colsR13 ++ colsR14)
      colsR07_ok colsR07_off
      (colsOK_chunk (f := colRok cert) (l1 := colsR08)
      (l2 := colsR09 ++ colsR10 ++ colsR11 ++ colsR12 ++ colsR13 ++ colsR14)
      colsR08_ok colsR08_off
      (colsOK_chunk (f := colRok cert) (l1 := colsR09)
      (l2 := colsR10 ++ colsR11 ++ colsR12 ++ colsR13 ++ colsR14)
      colsR09_ok colsR09_off
      (colsOK_chunk (f := colRok cert) (l1 := colsR10)
      (l2 := colsR11 ++ colsR12 ++ colsR13 ++ colsR14)
      colsR10_ok colsR10_off
      (colsOK_chunk (f := colRok cert) (l1 := colsR11)
      (l2 := colsR12 ++ colsR13 ++ colsR14)
      colsR11_ok colsR11_off
      (colsOK_chunk (f := colRok cert) (l1 := colsR12)
      (l2 := colsR13 ++ colsR14)
      colsR12_ok colsR12_off
      (colsOK_chunk (f := colRok cert) (l1 := colsR13)
      (l2 := colsR14)
      colsR13_ok colsR13_off
      (colsR14_ok)))))))))))))

theorem passes : Passes cert nr dr where
  hS := by decide +kernel
  hDEN := by decide +kernel
  hDY := by decide +kernel
  htd := by decide +kernel
  hdr := by decide +kernel
  h1 := derived_ok
  h2 := colsB_ok
  h3 := colsR_ok
  h4 := lengthB_ok
  h5 := lengthR_ok
  h6 := tail_ok
  h7 := bounds_ok
  h8 := final_ok

end FigureEight.Data
