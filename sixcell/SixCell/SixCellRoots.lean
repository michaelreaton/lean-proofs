import SixCell.SixCellCode
import SixCell.SixCellEquality

/-! # Consequences of the inner product restrictions -/
noncomputable section
namespace SixCell
open Finset
abbrev Idx := Fin 120

def ip (x : Cloud) (i j : Idx) := 2 * inner ℝ (x i) (x j)

lemma ip_comm (x : Cloud) (i j : Idx) : ip x i j = ip x j i := by
  unfold ip
  rw [real_inner_comm]

lemma pair_mem {i j : Idx} (h : i ≠ j) : (i,j) ∈ pairs := by
  have mem {ι : Type} [Fintype ι] [DecidableEq ι] {s : Finset (ι × ι)}
      (hs : s = off ι) {a b : ι} (h : a ≠ b) : (a,b) ∈ s := by
    subst s
    exact mem_filter.mpr ⟨mem_univ _, Ne.symm h⟩
  exact mem pairs_eq h

def Restricted (x : Cloud) : Prop :=
  OnSphere x ∧ ∀ i j, i ≠ j → errorFactor (ip x i j) = 0

lemma restricted_of_separation {x : Cloud} (hx : OnSphere x)
    (hs : ∀ i j, i ≠ j → ip x i j ≤ gold) : Restricted x := by
  have neg (q : PairIdx) (hq : q ∈ pairs) : basis14 (arg x q) ≤ 0 :=
    basis14_sign _ (arg_mem hx hq).1
      (hs _ _ (Ne.symm (off_ne (q := q) pairs_eq hq)))
  have e := base14 x hx
  rw [gap, basis14_zero, sub_zero] at e
  have z : total x basis14 = 0 := le_antisymm (sum_nonpos neg) e
  refine ⟨hx, fun i j hij => ?_⟩
  rw [show ip x i j = arg x (i,j) from rfl]
  have h : basis14 (arg x (i,j)) = 0 :=
    (sum_eq_zero_iff_of_nonpos neg).mp z _ (pair_mem hij)
  have k (t : ℝ) : basis14 t * (t - gold) = errorFactor t := by
    have e : basis14 t * (t-gold) = basis15 t := congrFun link15 t
    rw [e]
    unfold basis15 errorFactor
    ring
  rw [← k, h, zero_mul]

lemma restricted_of_equality {f : ℝ → ℝ} (hf : Strict f) {x : Cloud} (hx : OnSphere x)
    (he : energy f x = energy f vertices) : Restricted x :=
  ⟨hx, fun i j h => by
    rw [show ip x i j = arg x (i,j) from rfl]
    exact equality_roots hf hx he (pair_mem h)⟩

lemma vertices_restricted : Restricted vertices :=
  restricted_of_separation vertices_onSphere vertices_separated

lemma roots {t : ℝ} (h : errorFactor t = 0) :
    t = -2 ∨ t = -gold ∨ t = gold-1 ∨ t = -1 ∨
      t = 1-gold ∨ t = gold ∨ t = 0 ∨ t = 1 := by
  have a : t^2+t-1 = (t+gold) * (t-(gold-1)) := by linarith [golden]
  have b : t^2-t-1 = (t-gold) * (t-(1-gold)) := by linarith [golden]
  simp only [errorFactor, a, b, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at h
  grind

def contact (t : ℝ) :=
  (t+2)*(t^2+t-1)*(t+1)*t*(t-1)*(t-(1-gold))

lemma good_contact : Good contact := by
  have e : contact = fun t => (3+4*gold) + (5+7*gold)*zonal 1 t +
      (6+8*gold)*zonal 2 t + (6+7*gold)*zonal 3 t + (5+5*gold)*zonal 4 t +
      (3+3*gold)*zonal 5 t + (2+gold)*zonal 6 t + zonal 7 t := by
    funext t
    simp only [contact, poly1, poly2, poly3, poly4, poly5, poly6, poly7]
    ring
  rw [e]
  have := gold_bounds.1
  exact (((((((good_const _).add (moment1.scale _ (by linarith))).add
    (moment2.scale _ (by linarith))).add (moment3.scale _ (by linarith))).add
    (moment4.scale _ (by linarith))).add (moment5.scale _ (by linarith))).add
    (moment6.scale _ (by linarith))).add moment7

lemma contact_pos : 0 < contact gold := by
  have h := gold_bounds.1
  have hg : 0 < gold := by linarith
  have a : 0 < gold^2 + gold - 1 := by linarith [golden]
  have b : 0 < gold - 1 := by linarith
  have c : 0 < gold - (1-gold) := by linarith
  unfold contact
  positivity

lemma contact_zero {t : ℝ} (h : errorFactor t = 0) (ht : t ≠ gold) :
    contact t = 0 := by
  have u : (-gold)^2 + -gold - 1 = 0 := by linarith [golden]
  have v : (gold-1)^2 + (gold-1) - 1 = 0 := by linarith [golden]
  rcases roots h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | contradiction | simp only [contact, u, v]
  all_goals ring

lemma total_contact : total vertices contact = 120 * (12 * contact gold) := by
  have h : (-gold)^2 + -gold - 1 = 0 := by linarith [golden]
  have i : (gold-1)^2 + (gold-1) - 1 = 0 := by linarith [golden]
  rw [total_vertices]
  simp only [shellSum, contact, h, i]
  ring

open scoped Classical in
def near (x : Cloud) (i : Idx) (s : Finset Idx) := s.filter fun j => ip x i j = gold

lemma ip_self {x : Cloud} (hx : OnSphere x) (i : Idx) : ip x i i = 2 := by
  simp [ip, hx.2]

lemma exists_contacts {x : Cloud} (hx : Restricted x) :
    ∃ i, 12 ≤ (near x i univ).card := by
  classical
  have h := good_contact x hx.1
  rw [gap, total_contact, total, pairs_eq, off_sum] at h
  have e (i j : Idx) : (if j = i then (0:ℝ) else contact (arg x (i,j))) =
      if ip x i j = gold then contact gold else 0 := by
    change (if j = i then (0:ℝ) else contact (ip x i j)) = _
    by_cases hji : j = i
    · subst j
      simp [ip_self hx.1, ne_of_gt gold_bounds.2]
    by_cases hij : ip x i j = gold
    · simp [hji,hij]
    · simp [hji,hij, contact_zero (hx.2 _ _ (Ne.symm hji)) hij]
  have b : (∑ _i : Idx, 12 * contact gold) ≤
      ∑ i, ∑ j, if ip x i j = gold then contact gold else 0 := by
    simp only [e] at h
    simpa using (sub_nonneg.mp h)
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty b
  rw [← sum_filter, sum_const, nsmul_eq_mul] at hi
  refine ⟨i, ?_⟩
  exact_mod_cast (le_of_mul_le_mul_right hi contact_pos)

end SixCell
