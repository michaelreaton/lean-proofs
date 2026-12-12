import SixCell.SixCellBasic

noncomputable section
namespace SixCell


lemma poly0 (t : ℝ) : zonal 0 t = 1 * t^0 := by
  rw [zonal]
  ring
lemma poly1 (t : ℝ) : zonal 1 t = 1 * t^1 := by
  rw [zonal]
  ring
lemma moment1 : Good (zonal 1) := by
  apply good_zonal
  unfold shellSum
  simp only [poly1]
  ring
lemma poly2 (t : ℝ) : zonal 2 t = 1 * t^2 - 1 * t^0 := by
  rw [zonal, poly1, poly0]
  ring
lemma moment2 : Good (zonal 2) := by
  apply good_zonal
  unfold shellSum
  simp only [poly2]
  linear_combination ((48) * gold^0) * golden
lemma poly3 (t : ℝ) : zonal 3 t = 1 * t^3 - 2 * t^1 := by
  rw [zonal, poly2, poly1]
  ring
lemma moment3 : Good (zonal 3) := by
  apply good_zonal
  unfold shellSum
  simp only [poly3]
  ring
lemma poly4 (t : ℝ) : zonal 4 t = 1 * t^4 - 3 * t^2 + 1 * t^0 := by
  rw [zonal, poly3, poly2]
  ring
lemma moment4 : Good (zonal 4) := by
  apply good_zonal
  unfold shellSum
  simp only [poly4]
  linear_combination ((-48) * gold^1 + (48) * gold^2) * golden
lemma poly5 (t : ℝ) : zonal 5 t = 1 * t^5 - 4 * t^3 + 3 * t^1 := by
  rw [zonal, poly4, poly3]
  ring
lemma moment5 : Good (zonal 5) := by
  apply good_zonal
  unfold shellSum
  simp only [poly5]
  ring
lemma poly6 (t : ℝ) : zonal 6 t = 1 * t^6 - 5 * t^4 + 6 * t^2 - 1 * t^0 := by
  rw [zonal, poly5, poly4]
  ring
lemma moment6 : Good (zonal 6) := by
  apply good_zonal
  unfold shellSum
  simp only [poly6]
  linear_combination ((-24) * gold^0 + (-24) * gold^1 + (72) * gold^2 + (-96) * gold^3 + (48) * gold^4) * golden
lemma poly7 (t : ℝ) : zonal 7 t = 1 * t^7 - 6 * t^5 + 10 * t^3 - 4 * t^1 := by
  rw [zonal, poly6, poly5]
  ring
lemma moment7 : Good (zonal 7) := by
  apply good_zonal
  unfold shellSum
  simp only [poly7]
  ring
lemma poly8 (t : ℝ) : zonal 8 t = 1 * t^8 - 7 * t^6 + 15 * t^4 - 10 * t^2 + 1 * t^0 := by
  rw [zonal, poly7, poly6]
  ring
lemma moment8 : Good (zonal 8) := by
  apply good_zonal
  unfold shellSum
  simp only [poly8]
  linear_combination ((-72) * gold^0 + (216) * gold^1 + (-120) * gold^2 + (-240) * gold^3 + (240) * gold^4 + (-144) * gold^5 + (48) * gold^6) * golden
lemma poly9 (t : ℝ) : zonal 9 t = 1 * t^9 - 8 * t^7 + 21 * t^5 - 20 * t^3 + 5 * t^1 := by
  rw [zonal, poly8, poly7]
  ring
lemma moment9 : Good (zonal 9) := by
  apply good_zonal
  unfold shellSum
  simp only [poly9]
  ring
lemma poly10 (t : ℝ) : zonal 10 t = 1 * t^10 - 9 * t^8 + 28 * t^6 - 35 * t^4 + 15 * t^2 - 1 * t^0 := by
  rw [zonal, poly9, poly8]
  ring
lemma moment10 : Good (zonal 10) := by
  apply good_zonal
  unfold shellSum
  simp only [poly10]
  linear_combination ((96) * gold^0 + (-192) * gold^1 + (-504) * gold^2 + (1176) * gold^3 + (-840) * gold^5 + (504) * gold^6 + (-192) * gold^7 + (48) * gold^8) * golden
lemma poly11 (t : ℝ) : zonal 11 t = 1 * t^11 - 10 * t^9 + 36 * t^7 - 56 * t^5 + 35 * t^3 - 6 * t^1 := by
  rw [zonal, poly10, poly9]
  ring
lemma moment11 : Good (zonal 11) := by
  apply good_zonal
  unfold shellSum
  simp only [poly11]
  ring
lemma poly12 (t : ℝ) : zonal 12 t = 1 * t^12 - 11 * t^10 + 45 * t^8 - 84 * t^6 + 70 * t^4 - 21 * t^2 + 1 * t^0 := by
  rw [zonal, poly11, poly10]
  ring
lemma poly13 (t : ℝ) : zonal 13 t = 1 * t^13 - 12 * t^11 + 55 * t^9 - 120 * t^7 + 126 * t^5 - 56 * t^3 + 7 * t^1 := by
  rw [zonal, poly12, poly11]
  ring
lemma moment13 : Good (zonal 13) := by
  apply good_zonal
  unfold shellSum
  simp only [poly13]
  ring
lemma poly14 (t : ℝ) : zonal 14 t = 1 * t^14 - 13 * t^12 + 66 * t^10 - 165 * t^8 + 210 * t^6 - 126 * t^4 + 28 * t^2 - 1 * t^0 := by
  rw [zonal, poly13, poly12]
  ring
lemma moment14 : Good (zonal 14) := by
  apply good_zonal
  unfold shellSum
  simp only [poly14]
  linear_combination ((24) * gold^0 + (216) * gold^1 + (-984) * gold^2 + (-1680) * gold^3 + (6120) * gold^4 + (792) * gold^5 + (-10296) * gold^6 + (4752) * gold^7 + (3960) * gold^8 + (-3960) * gold^9 + (1320) * gold^10 + (-288) * gold^11 + (48) * gold^12) * golden
lemma poly15 (t : ℝ) : zonal 15 t = 1 * t^15 - 14 * t^13 + 78 * t^11 - 220 * t^9 + 330 * t^7 - 252 * t^5 + 84 * t^3 - 8 * t^1 := by
  rw [zonal, poly14, poly13]
  ring
lemma moment15 : Good (zonal 15) := by
  apply good_zonal
  unfold shellSum
  simp only [poly15]
  ring
lemma poly16 (t : ℝ) : zonal 16 t = 1 * t^16 - 15 * t^14 + 91 * t^12 - 286 * t^10 + 495 * t^8 - 462 * t^6 + 210 * t^4 - 36 * t^2 + 1 * t^0 := by
  rw [zonal, poly15, poly14]
  ring
lemma moment16 : Good (zonal 16) := by
  apply good_zonal
  unfold shellSum
  simp only [poly16]
  linear_combination ((-24) * gold^0 + (-120) * gold^1 + (-120) * gold^2 + (2880) * gold^3 + (-1320) * gold^4 + (-12936) * gold^5 + (13464) * gold^6 + (13728) * gold^7 + (-24024) * gold^8 + (3432) * gold^9 + (10296) * gold^10 + (-6864) * gold^11 + (1872) * gold^12 + (-336) * gold^13 + (48) * gold^14) * golden
lemma poly17 (t : ℝ) : zonal 17 t = 1 * t^17 - 16 * t^15 + 105 * t^13 - 364 * t^11 + 715 * t^9 - 792 * t^7 + 462 * t^5 - 120 * t^3 + 9 * t^1 := by
  rw [zonal, poly16, poly15]
  ring
lemma moment17 : Good (zonal 17) := by
  apply good_zonal
  unfold shellSum
  simp only [poly17]
  ring
lemma poly18 (t : ℝ) : zonal 18 t = 1 * t^18 - 17 * t^16 + 120 * t^14 - 455 * t^12 + 1001 * t^10 - 1287 * t^8 + 924 * t^6 - 330 * t^4 + 45 * t^2 - 1 * t^0 := by
  rw [zonal, poly17, poly16]
  ring
lemma moment18 : Good (zonal 18) := by
  apply good_zonal
  unfold shellSum
  simp only [poly18]
  linear_combination ((-48) * gold^0 + (-96) * gold^1 + (480) * gold^2 + (1440) * gold^3 + (-9000) * gold^4 + (8424) * gold^5 + (21216) * gold^6 + (-45240) * gold^7 + (4680) * gold^8 + (53040) * gold^9 + (-41496) * gold^10 + (-6552) * gold^11 + (21840) * gold^12 + (-10920) * gold^13 + (2520) * gold^14 + (-384) * gold^15 + (48) * gold^16) * golden
end SixCell
