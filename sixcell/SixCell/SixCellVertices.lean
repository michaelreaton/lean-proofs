import SixCell.SixCellData

noncomputable section
namespace SixCell
open Coordinates

/-- The vertices of the regular 600-cell, at unit circumradius. -/
def vertices : Cloud := fun i => point (pts.get i)

theorem vertices_onSphere : OnSphere vertices := by
  have inj (a b : Z) (ha : a ∈ coords) (hb : b ∈ coords) (e : val a / 2 = val b / 2) :
      a = b := by
    obtain ⟨l,u⟩ := gold_bounds
    simp [coords] at ha hb
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | norm_num [val] at e
    all_goals linarith
  constructor
  · intro i j e
    apply (List.nodup_iff_injective_get.mp unique : Function.Injective pts.get)
    obtain ⟨a,b,c,d⟩ := coord_valid _ (pts.get_mem i)
    obtain ⟨a',b',c',d'⟩ := coord_valid _ (pts.get_mem j)
    have h (k : Fin 4) := congrArg (fun x : V => x k) e
    exact Prod.ext (inj _ _ a a' (h 0)) (Prod.ext (inj _ _ b b' (h 1))
      (Prod.ext (inj _ _ c c' (h 2)) (inj _ _ d d' (h 3))))
  · intro i
    have e := dot_real (pts.get i) (pts.get i)
    rw [valid _ (pts.get_mem i), real_inner_self_eq_norm_sq] at e
    norm_num [val] at e
    unfold vertices
    rcases e with e|e <;> linarith [norm_nonneg (point (pts.get i))]

def shellSum (p : ℝ → ℝ) : ℝ :=
  p 2 + p (-2) + 30 * p 0 + 20 * (p 1 + p (-1)) +
    12 * (p gold + p (-gold) + p (gold-1) + p (1-gold))

theorem vertices_row (p : ℝ → ℝ) (i : Fin 120) :
    ∑ j, p (2 * inner ℝ (vertices i) (vertices j)) = shellSum p := by
  have h := ((distances _ (pts.get_mem i)).map (fun z => p (val z / 2))).sum_eq
  rw [List.map_map] at h
  have he (l : List P) (g : P → ℝ) : (l.map g).sum = ∑ j, g (l.get j) := by
    simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def] using
      congrArg (fun t => (List.map g t).sum) (List.ofFn_get l).symm
  rw [he] at h
  simp only [vertices, dot_real]
  refine h.trans ?_
  norm_num [hist, val, List.sum_replicate, shellSum]
  ring_nf

end SixCell
