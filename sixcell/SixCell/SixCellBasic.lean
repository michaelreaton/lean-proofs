import SixCell.SixCellTrace
import SixCell.SixCellVertices

noncomputable section
namespace SixCell
open Finset Set

abbrev PairIdx := Fin 120 × Fin 120
def off (ι : Type) [Fintype ι] [DecidableEq ι] : Finset (ι × ι) :=
  Finset.univ.filter fun p => p.2 ≠ p.1

lemma off_ne {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι × ι}
    {s : Finset (ι × ι)} (hs : s = off ι) (h : q ∈ s) : q.2 ≠ q.1 := by
  subst s
  exact (Finset.mem_filter.mp h).2

lemma off_sum {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι × ι → ℝ) :
    ∑ q ∈ off ι, f q = ∑ i, ∑ j, if j = i then 0 else f (i,j) := by
  simp only [off, sum_filter, Fintype.sum_prod_type, ite_not]

-- Keep the 14,280-term sum symbolic during elaboration.
private theorem existsPairs : ∃ s : Finset PairIdx, s = off (Fin 120) := ⟨_, rfl⟩

def pairs := Classical.choose existsPairs

theorem pairs_eq : pairs = off (Fin 120) := Classical.choose_spec existsPairs

def arg (x : Cloud) (q : PairIdx) : ℝ := 2 * inner ℝ (x q.1) (x q.2)

theorem arg_eq {x : Cloud} (h : OnSphere x) (q : PairIdx) :
    2 - arg x q = dist (x q.1) (x q.2) ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real, h.2, h.2]
  unfold arg
  ring

theorem arg_mem {x : Cloud} (h : OnSphere x) {q : PairIdx} (hq : q ∈ pairs) :
    arg x q ∈ Ico (-2 : ℝ) 2 := by
  have e : x q.1 ≠ x q.2 := h.1.ne (Ne.symm (off_ne (ι := Fin 120) (q := q) pairs_eq hq))
  have l := norm_add_sq_real (x q.1) (x q.2)
  rw [h.2, h.2] at l
  constructor
  · unfold arg
    nlinarith [sq_nonneg ‖x q.1 + x q.2‖]
  · linarith [arg_eq h q, pow_pos (dist_pos.mpr e) 2]

def total (x : Cloud) (p : ℝ → ℝ) : ℝ := ∑ q ∈ pairs, p (arg x q)

def gap (x : Cloud) (p : ℝ → ℝ) : ℝ := total x p - total vertices p

lemma total_energy {x : Cloud} (h : OnSphere x) (f : ℝ → ℝ) :
    total x (fun t => f (2 - t)) = energy f x := by
  simp only [total, arg_eq h, pairs_eq, off_sum, energy]

lemma total_all {x : Cloud} (h : OnSphere x) (p : ℝ → ℝ) :
    total x p + 120 * p 2 = ∑ i, ∑ j, p (2 * inner ℝ (x i) (x j)) := by
  have hd : 120 * p 2 = ∑ i : Fin 120, ∑ j : Fin 120,
      if j = i then p (2 * inner ℝ (x i) (x j)) else 0 := by
    simp [h.2]
  rw [hd, total, pairs_eq, off_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i <;> simp [arg, e]

lemma total_vertices (p : ℝ → ℝ) :
    total vertices p = 120 * (shellSum p - p 2) := by
  have h := total_all vertices_onSphere p
  simp only [vertices_row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  linarith

def Good (p : ℝ → ℝ) : Prop := ∀ x : Cloud, OnSphere x → 0 ≤ gap x p

lemma Good.add {p q : ℝ → ℝ} (hp : Good p) (hq : Good q) : Good (fun t => p t + q t) := by
  intro x hx
  have h := hp x hx
  have k := hq x hx
  simp only [gap, total, sum_add_distrib] at *
  linarith

lemma Good.scale {p : ℝ → ℝ} (hp : Good p) (a : ℝ) (ha : 0 ≤ a) :
    Good (fun t => a * p t) := by
  intro x hx
  simpa only [gap, total, ← mul_sum, ← mul_sub] using mul_nonneg ha (hp x hx)

lemma good_const (a : ℝ) : Good (fun _ => a) := by
  intro x _
  unfold gap total; exact sub_nonneg.mpr le_rfl

lemma good_zonal (n : ℕ) (h : shellSum (zonal n) = 0) : Good (zonal n) := by
  intro x hx
  rw [gap, total_vertices, h]
  linarith [total_all hx (zonal n), zonal_pos x hx.2 n]

end SixCell
