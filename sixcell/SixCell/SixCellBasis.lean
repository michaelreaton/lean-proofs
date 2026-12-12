import SixCell.SixCellMoments

/-!
# Linear programming witnesses for the Newton basis of the 600-cell

Each polynomial is the previous one times the next linear factor.
Pair conjugate nodes to stay in ℚ as often as possible. The auxiliary
polynomials skip degrees 11, 12 and 13, following Cohn and Kumar, §7.
For the last basis element, use degree 18 as in Cohn and Woo,
*Three-point bounds for energy minimization*, Appendix C, with a cubic
correction times the fixed vanishing polynomial. The coefficient of
the cubic is chosen to allow slack at both ends of the interval.
-/
noncomputable section
namespace SixCell


def errorFactor (t : ℝ) :=
  (t+2) * (t^2+t-1)^2 * (t+1)^2 * (t^2-t-1)^2 * t^2 * (t-1)^2

lemma vanishes (g : ℝ → ℝ) : total vertices (fun t => errorFactor t * g t) = 0 := by
  rw [total_vertices]
  have h : (-gold)^2 + -gold - 1 = 0 := by linarith [golden]
  have i : (gold-1)^2 + (gold-1) - 1 = 0 := by linarith [golden]
  have j : (1-gold)^2 - (1-gold) - 1 = 0 := by linarith [golden]
  have k : gold^2 - gold - 1 = 0 := by linarith [golden]
  simp only [shellSum, errorFactor, h, i, j, k]
  ring

lemma factor_nonneg {t : ℝ} (ht : -2 ≤ t) : 0 ≤ errorFactor t := by
  have : 0 ≤ t+2 := by linarith
  unfold errorFactor
  positivity

def correction (a b c d t : ℝ) :=
  errorFactor t * (a + b * (t+2) + c * (t+2)^2 + d * (t+2)^3)

lemma good_correction (a b c d : ℝ) (l : 0 ≤ a) (r : 0 ≤ a+4*b+16*c+64*d)
    (conc : c ≤ 0) (third : d ≤ 0) : Good (correction a b c d) := by
  intro x hx
  rw [gap, show total vertices (correction a b c d) = 0 from vanishes _, sub_zero]
  apply Finset.sum_nonneg
  intro q hq
  obtain ⟨ht,hu⟩ := arg_mem hx hq
  set t := arg x q
  refine mul_nonneg (factor_nonneg ht) ?_
  have u := mul_nonneg (sub_nonneg.mpr hu.le) l
  have v := mul_nonneg (show 0 ≤ t+2 by linarith) r
  have w := mul_nonneg (neg_nonneg.mpr conc)
    (mul_nonneg (sub_nonneg.mpr hu.le) (show 0 ≤ t+2 by linarith))
  have z := mul_nonneg (neg_nonneg.mpr third)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu.le) (show 0 ≤ t+2 by linarith))
      (show 0 ≤ t+6 by linarith))
  linarith

def basis0 (_t : ℝ) : ℝ := 1
def basis1 (t : ℝ) : ℝ := (t+2)
lemma link1 : (fun t => basis0 t * (t - (-2))) = basis1 := by
  funext t
  unfold basis0 basis1
  ring
def basis2 (t : ℝ) : ℝ := (t+2) * (t+gold)
lemma link2 : (fun t => basis1 t * (t - (-gold))) = basis2 := by
  funext t
  unfold basis1 basis2
  ring
def basis3 (t : ℝ) : ℝ := (t+2) * (t^2+t-1)
lemma link3 : (fun t => basis2 t * (t - (gold-1))) = basis3 := by
  funext t
  unfold basis2 basis3
  linear_combination -((t+2)) * golden
def basis4 (t : ℝ) : ℝ := (t+2) * (t^2+t-1) * (t+gold)
lemma link4 : (fun t => basis3 t * (t - (-gold))) = basis4 := by
  funext t
  unfold basis3 basis4
  ring
def basis5 (t : ℝ) : ℝ := (t+2) * (t^2+t-1) * (t^2+t-1)
lemma link5 : (fun t => basis4 t * (t - (gold-1))) = basis5 := by
  funext t
  unfold basis4 basis5
  linear_combination -((t+2) * (t^2+t-1)) * golden
def basis6 (t : ℝ) : ℝ := (t+2) * (t^2+t-1) * (t^2+t-1) * (t+1)
lemma link6 : (fun t => basis5 t * (t - (-1))) = basis6 := by
  funext t
  unfold basis5 basis6
  ring
def basis7 (t : ℝ) : ℝ := (t+2) * (t^2+t-1) * (t^2+t-1) * (t+1) * (t+1)
lemma link7 : (fun t => basis6 t * (t - (-1))) = basis7 := by
  funext t
  unfold basis6 basis7
  ring
def basis8 (t : ℝ) : ℝ := (t+2) * (t^2+t-1) * (t^2+t-1) * (t+1) * (t+1) * (t-(1-gold))
lemma link8 : (fun t => basis7 t * (t - (1-gold))) = basis8 := by
  funext t
  unfold basis7 basis8
  ring
def basis9 (t : ℝ) : ℝ := (t+2) * (t^2+t-1) * (t^2+t-1) * (t+1) * (t+1) * (t^2-t-1)
lemma link9 : (fun t => basis8 t * (t - gold)) = basis9 := by
  funext t
  unfold basis8 basis9
  linear_combination -((t+2) * (t^2+t-1) * (t^2+t-1) * (t+1) * (t+1)) * golden
def basis10 (t : ℝ) : ℝ := (t+2) * (t^2+t-1) * (t^2+t-1) * (t+1) * (t+1) * (t^2-t-1) * t
lemma link10 : (fun t => basis9 t * (t - (0))) = basis10 := by
  funext t
  unfold basis9 basis10
  ring
def basis11 (t : ℝ) : ℝ := (t+2) * (t^2+t-1) * (t^2+t-1) * (t+1) * (t+1) * (t^2-t-1) * t * t
lemma link11 : (fun t => basis10 t * (t - (0))) = basis11 := by
  funext t
  unfold basis10 basis11
  ring
def basis12 (t : ℝ) : ℝ := (t+2) * (t^2+t-1) * (t^2+t-1) * (t+1) * (t+1) * (t^2-t-1) * t * t * (t-1)
lemma link12 : (fun t => basis11 t * (t - (1))) = basis12 := by
  funext t
  unfold basis11 basis12
  ring
def basis13 (t : ℝ) : ℝ := (t+2) * (t^2+t-1) * (t^2+t-1) * (t+1) * (t+1) * (t^2-t-1) * t * t * (t-1) * (t-1)
lemma link13 : (fun t => basis12 t * (t - (1))) = basis13 := by
  funext t
  unfold basis12 basis13
  ring
def basis14 (t : ℝ) : ℝ := (t+2) * (t^2+t-1) * (t^2+t-1) * (t+1) * (t+1) * (t^2-t-1) * t * t * (t-1) * (t-1) * (t-(1-gold))
lemma link14 : (fun t => basis13 t * (t - (1-gold))) = basis14 := by
  funext t
  unfold basis13 basis14
  ring
def basis15 (t : ℝ) : ℝ := (t+2) * (t^2+t-1) * (t^2+t-1) * (t+1) * (t+1) * (t^2-t-1) * t * t * (t-1) * (t-1) * (t^2-t-1)
lemma link15 : (fun t => basis14 t * (t - gold)) = basis15 := by
  funext t
  unfold basis14 basis15
  linear_combination -((t+2) * (t^2+t-1) * (t^2+t-1) * (t+1) * (t+1) * (t^2-t-1) * t * t * (t-1) * (t-1)) * golden

lemma base0 : Good basis0 := by
  have h : basis0 = fun t => (1) := by
    funext t
    unfold basis0
    ring
  rw [h]
  exact (good_const (1))

lemma base1 : Good basis1 := by
  have h : basis1 = fun t => (2) +
      (1) * zonal 1 t := by
    funext t
    unfold basis1
    simp only [poly1]
    ring
  rw [h]
  obtain ⟨lo,hi⟩ := gold_bounds
  exact ((good_const (2)).add
    (moment1.scale (1) (by linarith)))

lemma base2 : Good basis2 := by
  have h : basis2 = fun t => (1 + 2 * gold) +
      (2 + 1 * gold) * zonal 1 t +
      (1) * zonal 2 t := by
    funext t
    unfold basis2
    simp only [poly1, poly2]
    ring
  rw [h]
  obtain ⟨lo,hi⟩ := gold_bounds
  exact (((good_const (1 + 2 * gold)).add
    (moment1.scale (2 + 1 * gold) (by linarith))).add
    (moment2.scale (1) (by linarith)))

lemma base3 : Good basis3 := by
  have h : basis3 = fun t => (1) +
      (3) * zonal 1 t +
      (3) * zonal 2 t +
      (1) * zonal 3 t := by
    funext t
    unfold basis3
    simp only [poly1, poly2, poly3]
    ring
  rw [h]
  obtain ⟨lo,hi⟩ := gold_bounds
  exact ((((good_const (1)).add
    (moment1.scale (3) (by linarith))).add
    (moment2.scale (3) (by linarith))).add
    (moment3.scale (1) (by linarith)))

lemma base4 : Good basis4 := by
  have h : basis4 = fun t => (3 + 1 * gold) +
      (4 + 3 * gold) * zonal 1 t +
      (4 + 3 * gold) * zonal 2 t +
      (3 + 1 * gold) * zonal 3 t +
      (1) * zonal 4 t := by
    funext t
    unfold basis4
    simp only [poly1, poly2, poly3, poly4]
    ring
  rw [h]
  obtain ⟨lo,hi⟩ := gold_bounds
  exact (((((good_const (3 + 1 * gold)).add
    (moment1.scale (4 + 3 * gold) (by linarith))).add
    (moment2.scale (4 + 3 * gold) (by linarith))).add
    (moment3.scale (3 + 1 * gold) (by linarith))).add
    (moment4.scale (1) (by linarith)))

lemma base5 : Good basis5 := by
  have h : basis5 = fun t => (6) +
      (8) * zonal 1 t +
      (8) * zonal 2 t +
      (7) * zonal 3 t +
      (4) * zonal 4 t +
      (1) * zonal 5 t := by
    funext t
    unfold basis5
    simp only [poly1, poly2, poly3, poly4, poly5]
    ring
  rw [h]
  obtain ⟨lo,hi⟩ := gold_bounds
  exact ((((((good_const (6)).add
    (moment1.scale (8) (by linarith))).add
    (moment2.scale (8) (by linarith))).add
    (moment3.scale (7) (by linarith))).add
    (moment4.scale (4) (by linarith))).add
    (moment5.scale (1) (by linarith)))

lemma base6 : Good basis6 := by
  have h : basis6 = fun t => (14) +
      (22) * zonal 1 t +
      (23) * zonal 2 t +
      (19) * zonal 3 t +
      (12) * zonal 4 t +
      (5) * zonal 5 t +
      (1) * zonal 6 t := by
    funext t
    unfold basis6
    simp only [poly1, poly2, poly3, poly4, poly5, poly6]
    ring
  rw [h]
  obtain ⟨lo,hi⟩ := gold_bounds
  exact (((((((good_const (14)).add
    (moment1.scale (22) (by linarith))).add
    (moment2.scale (23) (by linarith))).add
    (moment3.scale (19) (by linarith))).add
    (moment4.scale (12) (by linarith))).add
    (moment5.scale (5) (by linarith))).add
    (moment6.scale (1) (by linarith)))

lemma base7 : Good basis7 := by
  have h : basis7 = fun t => (36) +
      (59) * zonal 1 t +
      (64) * zonal 2 t +
      (54) * zonal 3 t +
      (36) * zonal 4 t +
      (18) * zonal 5 t +
      (6) * zonal 6 t +
      (1) * zonal 7 t := by
    funext t
    unfold basis7
    simp only [poly1, poly2, poly3, poly4, poly5, poly6, poly7]
    ring
  rw [h]
  obtain ⟨lo,hi⟩ := gold_bounds
  exact ((((((((good_const (36)).add
    (moment1.scale (59) (by linarith))).add
    (moment2.scale (64) (by linarith))).add
    (moment3.scale (54) (by linarith))).add
    (moment4.scale (36) (by linarith))).add
    (moment5.scale (18) (by linarith))).add
    (moment6.scale (6) (by linarith))).add
    (moment7.scale (1) (by linarith)))

lemma base8 : Good basis8 := by
  have h : basis8 = fun t => (23 + 36 * gold) +
      (41 + 59 * gold) * zonal 1 t +
      (49 + 64 * gold) * zonal 2 t +
      (46 + 54 * gold) * zonal 3 t +
      (36 + 36 * gold) * zonal 4 t +
      (24 + 18 * gold) * zonal 5 t +
      (13 + 6 * gold) * zonal 6 t +
      (5 + 1 * gold) * zonal 7 t +
      (1) * zonal 8 t := by
    funext t
    unfold basis8
    simp only [poly1, poly2, poly3, poly4, poly5, poly6, poly7, poly8]
    ring
  rw [h]
  obtain ⟨lo,hi⟩ := gold_bounds
  exact (((((((((good_const (23 + 36 * gold)).add
    (moment1.scale (41 + 59 * gold) (by linarith))).add
    (moment2.scale (49 + 64 * gold) (by linarith))).add
    (moment3.scale (46 + 54 * gold) (by linarith))).add
    (moment4.scale (36 + 36 * gold) (by linarith))).add
    (moment5.scale (24 + 18 * gold) (by linarith))).add
    (moment6.scale (13 + 6 * gold) (by linarith))).add
    (moment7.scale (5 + 1 * gold) (by linarith))).add
    (moment8.scale (1) (by linarith)))

lemma base9 : Good basis9 := by
  have h : basis9 = fun t => (5) +
      (13) * zonal 1 t +
      (23) * zonal 2 t +
      (31) * zonal 3 t +
      (34) * zonal 4 t +
      (31) * zonal 5 t +
      (23) * zonal 6 t +
      (13) * zonal 7 t +
      (5) * zonal 8 t +
      (1) * zonal 9 t := by
    funext t
    unfold basis9
    simp only [poly1, poly2, poly3, poly4, poly5, poly6, poly7, poly8, poly9]
    ring
  rw [h]
  obtain ⟨lo,hi⟩ := gold_bounds
  exact ((((((((((good_const (5)).add
    (moment1.scale (13) (by linarith))).add
    (moment2.scale (23) (by linarith))).add
    (moment3.scale (31) (by linarith))).add
    (moment4.scale (34) (by linarith))).add
    (moment5.scale (31) (by linarith))).add
    (moment6.scale (23) (by linarith))).add
    (moment7.scale (13) (by linarith))).add
    (moment8.scale (5) (by linarith))).add
    (moment9.scale (1) (by linarith)))

lemma base10 : Good basis10 := by
  have h : basis10 = fun t => (13) +
      (28) * zonal 1 t +
      (44) * zonal 2 t +
      (57) * zonal 3 t +
      (62) * zonal 4 t +
      (57) * zonal 5 t +
      (44) * zonal 6 t +
      (28) * zonal 7 t +
      (14) * zonal 8 t +
      (5) * zonal 9 t +
      (1) * zonal 10 t := by
    funext t
    unfold basis10
    simp only [poly1, poly2, poly3, poly4, poly5, poly6, poly7, poly8, poly9, poly10]
    ring
  rw [h]
  obtain ⟨lo,hi⟩ := gold_bounds
  exact (((((((((((good_const (13)).add
    (moment1.scale (28) (by linarith))).add
    (moment2.scale (44) (by linarith))).add
    (moment3.scale (57) (by linarith))).add
    (moment4.scale (62) (by linarith))).add
    (moment5.scale (57) (by linarith))).add
    (moment6.scale (44) (by linarith))).add
    (moment7.scale (28) (by linarith))).add
    (moment8.scale (14) (by linarith))).add
    (moment9.scale (5) (by linarith))).add
    (moment10.scale (1) (by linarith)))

lemma base11 : Good basis11 := by
  have h : basis11 = fun t => (77/3) +
      (160/3) * zonal 1 t +
      (14257/180) * zonal 2 t +
      (9019/90) * zonal 3 t +
      (6427/60) * zonal 4 t +
      (4501/45) * zonal 5 t +
      (7111/90) * zonal 6 t +
      (799/15) * zonal 7 t +
      (871/30) * zonal 8 t +
      (61/5) * zonal 9 t +
      (101/30) * zonal 10 t +
      (77/180) * zonal 14 t +
      (17/90) * zonal 15 t +
      (7/36) * zonal 16 t +
      (1/15) * zonal 17 t +
      correction (29/90) (37/180) (-1/15) (0) t := by
    funext t
    unfold basis11
    unfold correction errorFactor
    simp only [poly1, poly2, poly3, poly4, poly5, poly6, poly7, poly8, poly9, poly10, poly14, poly15, poly16, poly17]
    ring
  rw [h]
  obtain ⟨lo,hi⟩ := gold_bounds
  exact ((((((((((((((((good_const (77/3)).add
    (moment1.scale (160/3) (by linarith))).add
    (moment2.scale (14257/180) (by linarith))).add
    (moment3.scale (9019/90) (by linarith))).add
    (moment4.scale (6427/60) (by linarith))).add
    (moment5.scale (4501/45) (by linarith))).add
    (moment6.scale (7111/90) (by linarith))).add
    (moment7.scale (799/15) (by linarith))).add
    (moment8.scale (871/30) (by linarith))).add
    (moment9.scale (61/5) (by linarith))).add
    (moment10.scale (101/30) (by linarith))).add
    (moment14.scale (77/180) (by linarith))).add
    (moment15.scale (17/90) (by linarith))).add
    (moment16.scale (7/36) (by linarith))).add
    (moment17.scale (1/15) (by linarith))).add
    (good_correction (29/90) (37/180) (-1/15) (0) (by linarith) (by linarith) (by linarith) (by linarith)))

lemma base12 : Good basis12 := by
  have h : basis12 = fun t => (62/3) +
      (124/3) * zonal 1 t +
      (10273/180) * zonal 2 t +
      (3143/45) * zonal 3 t +
      (4363/60) * zonal 4 t +
      (3109/45) * zonal 5 t +
      (5089/90) * zonal 6 t +
      (616/15) * zonal 7 t +
      (739/30) * zonal 8 t +
      (59/5) * zonal 9 t +
      (119/30) * zonal 10 t +
      (173/180) * zonal 14 t +
      (34/45) * zonal 15 t +
      (19/36) * zonal 16 t +
      (4/15) * zonal 17 t +
      correction (13/45) (193/180) (-4/15) (0) t := by
    funext t
    unfold basis12
    unfold correction errorFactor
    simp only [poly1, poly2, poly3, poly4, poly5, poly6, poly7, poly8, poly9, poly10, poly14, poly15, poly16, poly17]
    ring
  rw [h]
  obtain ⟨lo,hi⟩ := gold_bounds
  exact ((((((((((((((((good_const (62/3)).add
    (moment1.scale (124/3) (by linarith))).add
    (moment2.scale (10273/180) (by linarith))).add
    (moment3.scale (3143/45) (by linarith))).add
    (moment4.scale (4363/60) (by linarith))).add
    (moment5.scale (3109/45) (by linarith))).add
    (moment6.scale (5089/90) (by linarith))).add
    (moment7.scale (616/15) (by linarith))).add
    (moment8.scale (739/30) (by linarith))).add
    (moment9.scale (59/5) (by linarith))).add
    (moment10.scale (119/30) (by linarith))).add
    (moment14.scale (173/180) (by linarith))).add
    (moment15.scale (34/45) (by linarith))).add
    (moment16.scale (19/36) (by linarith))).add
    (moment17.scale (4/15) (by linarith))).add
    (good_correction (13/45) (193/180) (-4/15) (0) (by linarith) (by linarith) (by linarith) (by linarith)))

lemma base13 : Good basis13 := by
  have h : basis13 = fun t => (40/3) +
      (80/3) * zonal 1 t +
      (1309/36) * zonal 2 t +
      (398/9) * zonal 3 t +
      (547/12) * zonal 4 t +
      (391/9) * zonal 5 t +
      (643/18) * zonal 6 t +
      (79/3) * zonal 7 t +
      (97/6) * zonal 8 t +
      (8) * zonal 9 t +
      (17/6) * zonal 10 t +
      (29/36) * zonal 14 t +
      (7/9) * zonal 15 t +
      (23/36) * zonal 16 t +
      (1/3) * zonal 17 t +
      correction (4/9) (49/36) (-1/3) (0) t := by
    funext t
    unfold basis13
    unfold correction errorFactor
    simp only [poly1, poly2, poly3, poly4, poly5, poly6, poly7, poly8, poly9, poly10, poly14, poly15, poly16, poly17]
    ring
  rw [h]
  obtain ⟨lo,hi⟩ := gold_bounds
  exact ((((((((((((((((good_const (40/3)).add
    (moment1.scale (80/3) (by linarith))).add
    (moment2.scale (1309/36) (by linarith))).add
    (moment3.scale (398/9) (by linarith))).add
    (moment4.scale (547/12) (by linarith))).add
    (moment5.scale (391/9) (by linarith))).add
    (moment6.scale (643/18) (by linarith))).add
    (moment7.scale (79/3) (by linarith))).add
    (moment8.scale (97/6) (by linarith))).add
    (moment9.scale (8) (by linarith))).add
    (moment10.scale (17/6) (by linarith))).add
    (moment14.scale (29/36) (by linarith))).add
    (moment15.scale (7/9) (by linarith))).add
    (moment16.scale (23/36) (by linarith))).add
    (moment17.scale (1/3) (by linarith))).add
    (good_correction (4/9) (49/36) (-1/3) (0) (by linarith) (by linarith) (by linarith) (by linarith)))

lemma last_bound : Good (fun t => basis14 t - zonal 1 t) := by
  have h : (fun t => basis14 t - zonal 1 t) = fun t => (25/3 + 40/3 * gold) +
      (47/3 + 80/3 * gold) * zonal 1 t +
      (3247/144 + 1309/36 * gold) * zonal 2 t +
      (493/18 + 398/9 * gold) * zonal 3 t +
      (1357/48 + 547/12 * gold) * zonal 4 t +
      (241/9 + 391/9 * gold) * zonal 5 t +
      (1591/72 + 643/18 * gold) * zonal 6 t +
      (49/3 + 79/3 * gold) * zonal 7 t +
      (241/24 + 97/6 * gold) * zonal 8 t +
      (5 + 8 * gold) * zonal 9 t +
      (43/24 + 17/6 * gold) * zonal 10 t +
      (83/144 + 29/36 * gold) * zonal 14 t +
      (11/18 + 7/9 * gold) * zonal 15 t +
      (65/144 + 23/36 * gold) * zonal 16 t +
      (1/3 + 1/3 * gold) * zonal 17 t +
      (1/12) * zonal 18 t +
      correction (-17/36 + 4/9 * gold) (43/144 + 49/36 * gold) (1/3 + -1/3 * gold) (-1/12) t := by
    funext t
    unfold basis14
    unfold correction errorFactor
    simp only [poly1, poly2, poly3, poly4, poly5, poly6, poly7, poly8, poly9, poly10, poly14, poly15, poly16, poly17, poly18]
    ring
  rw [h]
  obtain ⟨lo,hi⟩ := gold_bounds
  have gl : 8/5 < gold := by nlinarith [golden]
  have gu : gold < 5/3 := by nlinarith [golden]
  exact (((((((((((((((((good_const (25/3 + 40/3 * gold)).add
    (moment1.scale (47/3 + 80/3 * gold) (by linarith))).add
    (moment2.scale (3247/144 + 1309/36 * gold) (by linarith))).add
    (moment3.scale (493/18 + 398/9 * gold) (by linarith))).add
    (moment4.scale (1357/48 + 547/12 * gold) (by linarith))).add
    (moment5.scale (241/9 + 391/9 * gold) (by linarith))).add
    (moment6.scale (1591/72 + 643/18 * gold) (by linarith))).add
    (moment7.scale (49/3 + 79/3 * gold) (by linarith))).add
    (moment8.scale (241/24 + 97/6 * gold) (by linarith))).add
    (moment9.scale (5 + 8 * gold) (by linarith))).add
    (moment10.scale (43/24 + 17/6 * gold) (by linarith))).add
    (moment14.scale (83/144 + 29/36 * gold) (by linarith))).add
    (moment15.scale (11/18 + 7/9 * gold) (by linarith))).add
    (moment16.scale (65/144 + 23/36 * gold) (by linarith))).add
    (moment17.scale (1/3 + 1/3 * gold) (by linarith))).add
    (moment18.scale (1/12) (by linarith))).add
    (good_correction (-17/36 + 4/9 * gold) (43/144 + 49/36 * gold) (1/3 + -1/3 * gold) (-1/12) (by linarith) (by linarith) (by linarith) (by linarith)))

lemma base14 : Good basis14 := by
  simpa only [sub_add_cancel] using last_bound.add moment1

end SixCell
