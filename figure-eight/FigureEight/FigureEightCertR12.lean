import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsR12`. -/

namespace FigureEight.Data

open FigureEight

theorem colsR12_ok : colsOK (colRok cert) (13) colsR12 = true := by decide +kernel

end FigureEight.Data
