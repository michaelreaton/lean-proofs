import Pentagulation.PentagulationStatement

namespace Pentagulation

/-- Each dart of the rotation system is an oriented edge of the simple graph. -/
noncomputable def SphereMap.dartEquiv {n p v : ℕ} (M : SphereMap n p v) :
    Dart n p ≃ M.graph.Dart :=
  Equiv.ofBijective (fun d => ⟨(M.tail d, M.tail (M.reverse d)), ⟨d, rfl, rfl⟩⟩)
    ⟨fun _ _ h => M.unique_dart (congrArg SimpleGraph.Dart.toProd h), by
      intro e
      obtain ⟨d, hu, hw⟩ := e.adj
      exact ⟨d, SimpleGraph.Dart.ext _ _ (Prod.ext hu hw)⟩⟩

/-- Deleting the neighbors of a vertex of degree below three isolates it. -/
theorem ThreeConnected.degree_ge_three {v : ℕ} {G : SimpleGraph (Fin v)}
    [DecidableRel G.Adj] (hc : ThreeConnected G) (u : Fin v) : 3 ≤ G.degree u := by
  by_contra! hu
  let R := G.neighborFinset u
  have huR : u ∉ R := by simp [R]
  have hcard : (insert u R).card < (Finset.univ : Finset (Fin v)).card := by
    rw [Finset.card_insert_of_notMem huR, Finset.card_univ, Fintype.card_fin]
    change G.degree u + 1 < v
    have hv := hc.1
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hwu : w ≠ u := fun he => hw (he ▸ Finset.mem_insert_self _ _)
  have hwR : w ∉ R := fun he => hw (Finset.mem_insert_of_mem he)
  let a : {x : Fin v // x ∉ R} := ⟨u, huR⟩
  let b : {x : Fin v // x ∉ R} := ⟨w, hwR⟩
  have hab : a ≠ b := fun he => hwu (congrArg Subtype.val he).symm
  let H := G.induce {x | x ∉ R}
  have connected : H.Connected := hc.2 R (show G.degree u ≤ 2 by omega)
  have isolated (x : {x : Fin v // x ∉ R}) (h : H.Adj a x) : False :=
    x.property ((G.mem_neighborFinset u x.val).mpr h)
  obtain ⟨walk⟩ := connected.preconnected a b
  have ends : ∀ {z}, H.Walk a z → z = a := by
    intro z w
    cases w with
    | nil => rfl
    | cons edge _ => exact (isolated _ edge).elim
  exact hab (ends walk).symm

/-- Euler, dart incidence and vertex degrees give the basic lower bound and parity. -/
theorem incidence_bounds {n p : ℕ} (h : Admits n p) :
    n + 6 ≤ p ∧ p % 2 = n % 2 := by
  classical
  obtain ⟨_, v, M, hconn⟩ := h
  have hcard : Fintype.card M.graph.Dart = n + 5 * p := by
    rw [← Fintype.card_congr M.dartEquiv]
    simp [Dart, mul_comm]
  have hdegrees : 3 * v ≤ n + 5 * p := by
    rw [← hcard, SimpleGraph.dart_card_eq_sum_degrees]
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ)
      (fun u _ => hconn.degree_ge_three u)
  have hedges := M.graph.dart_card_eq_twice_card_edges
  rw [hcard] at hedges
  have heuler := M.euler
  omega

/-- The only possible sizes below 27 that survive the incidence bounds. -/
theorem smaller_thirteen_cases {p : ℕ} (h : Admits 13 p) (hp : p < 27) :
    p = 19 ∨ p = 21 ∨ p = 23 ∨ p = 25 := by
  obtain ⟨hmin, parity⟩ := incidence_bounds h
  omega

end Pentagulation
