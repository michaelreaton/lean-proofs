import UnilluminableRooms.UnilluminableRoomsAssemblyLinks

/-!
# Graphs of assemblies: necessity

`graphNecessity`: the graph of every assembly is connected and an induced subgraph of the square
grid (`GraphNecessity`). The sources of an assembly lie in one translate of `4ℤ²`, two modules
joined by a connector sit at distance `4` along an axis, and two modules at that distance meet,
hence are joined by a connector.

* `inRoom_module`: the lattice points of any module at `s` are the `3 × 3` box around `s` and the
  four tips `s ± 2e` (whatever its wings);
* `contact_shape`: two modules that meet in exactly one point sit at `s` and `s ± 4e`, and the
  point is `s ± 2e`.
-/

namespace UnilluminableRooms
namespace Assembly

/-- The lattice points of a module at the A-point `s`. -/
def ModAt (s x : Pt) : Prop :=
  (s.1 - 1 ≤ x.1 ∧ x.1 ≤ s.1 + 1 ∧ s.2 - 1 ≤ x.2 ∧ x.2 ≤ s.2 + 1) ∨
  (x.2 = s.2 ∧ (x.1 = s.1 + 2 ∨ x.1 = s.1 - 2)) ∨
  (x.1 = s.1 ∧ (x.2 = s.2 + 2 ∨ x.2 = s.2 - 2))

theorem wing_shape {s : Pt} (k : Fin 4) {t : Tile}
    (hodd : ((s + d4 k).1 + (s + d4 k).2) % 2 = 1) (hc : s + d4 k ∈ t.verts)
    (hns : s ∉ t.verts) : t = secC (s + d4 k) k ∨ t = secC (s + d4 k) (k + 3) := by
  obtain ⟨m, rfl⟩ := (mem_verts_C hodd t).1 hc
  rw [mem_secC hodd] at hns
  have hs' : s + d4 k + d4 (k + 2) = s := by rw [d4_add_two]; abel
  have key : ∀ k m : Fin 4, m = k ∨ m = k + 3 ∨ m = k + 2 ∨ m + 1 = k + 2 := by decide
  rcases key k m with h | h | h | h
  · left; rw [h]
  · right; rw [h]
  · exact absurd (Or.inr (Or.inl (by rw [h, hs']))) hns
  · exact absurd (Or.inr (Or.inr (by rw [h, hs']))) hns

theorem inRoom_module {s : Pt} {M : Finset Tile} (h : IsModuleAt s M) (x : Pt) :
    InRoom M x ↔ ModAt s x := by
  obtain ⟨hA, w, hw, hM⟩ := h
  have hs : (s.1 + s.2) % 2 = 0 := by rw [isA_iff] at hA; omega
  have hodd : ∀ k : Fin 4, ((s + d4 k).1 + (s + d4 k).2) % 2 = 1 := by
    intro k; obtain ⟨x, y⟩ := s; fin_cases k <;> simp [d4] at hs ⊢ <;> omega
  have hshape : ∀ k, w k = secC (s + d4 k) k ∨ w k = secC (s + d4 k) (k + 3) := fun k =>
    wing_shape k (hodd k) (by rw [← cNbr_eq]; exact (hw k).1) (hw k).2
  have tip_mem : ∀ k, s + d4 k + d4 k ∈ (w k).verts := by
    intro k
    rcases hshape k with h | h <;> rw [h, mem_secC (hodd k)]
    · exact Or.inr (Or.inl rfl)
    · right; right
      rw [show k + 3 + 1 = k from (by decide : ∀ k : Fin 4, k + 3 + 1 = k) k]
  have src_mem : ∀ m, secP s m ∈ M := fun m =>
    (hM _).2 (Or.inl ((mem_secP hs m s).2 (Or.inl rfl)))
  constructor
  · rintro ⟨t, ht, hx⟩
    rcases (hM t).1 ht with hst | ⟨k, rfl⟩
    · obtain ⟨m, rfl⟩ := (mem_verts_P hs t).1 hst
      rw [mem_secP hs] at hx
      obtain ⟨a, b⟩ := s
      obtain ⟨x1, x2⟩ := x
      unfold ModAt
      fin_cases m <;> simp [d8, Prod.ext_iff] at hx <;> omega
    · rcases hshape k with h | h <;> rw [h, mem_secC (hodd k)] at hx <;>
        obtain ⟨a, b⟩ := s <;> obtain ⟨x1, x2⟩ := x <;> unfold ModAt <;>
        fin_cases k <;> simp [d4, Prod.ext_iff] at hx <;> omega
  · intro hx
    unfold ModAt at hx
    rcases hx with hbox | ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
    · obtain hd | ⟨m, hm⟩ := box_cases (d := x - s) (by simp only [Prod.fst_sub]; omega)
        (by simp only [Prod.fst_sub]; omega) (by simp only [Prod.snd_sub]; omega)
        (by simp only [Prod.snd_sub]; omega)
      · rw [sub_eq_zero] at hd
        exact ⟨secP s 0, src_mem 0, (mem_secP hs 0 x).2 (Or.inl hd)⟩
      · refine ⟨secP s m, src_mem m, (mem_secP hs m x).2 (Or.inr (Or.inl ?_))⟩
        rw [← hm]; abel
    all_goals
      first
      | exact ⟨w 0, (hM _).2 (Or.inr ⟨0, rfl⟩), by
          convert tip_mem 0 using 1; obtain ⟨a, b⟩ := s; obtain ⟨x1, x2⟩ := x
          simp [d4, Prod.ext_iff] at h1 h2 ⊢; omega⟩
      | exact ⟨w 1, (hM _).2 (Or.inr ⟨1, rfl⟩), by
          convert tip_mem 1 using 1; obtain ⟨a, b⟩ := s; obtain ⟨x1, x2⟩ := x
          simp [d4, Prod.ext_iff] at h1 h2 ⊢; omega⟩
      | exact ⟨w 2, (hM _).2 (Or.inr ⟨2, rfl⟩), by
          convert tip_mem 2 using 1; obtain ⟨a, b⟩ := s; obtain ⟨x1, x2⟩ := x
          simp [d4, Prod.ext_iff] at h1 h2 ⊢; omega⟩
      | exact ⟨w 3, (hM _).2 (Or.inr ⟨3, rfl⟩), by
          convert tip_mem 3 using 1; obtain ⟨a, b⟩ := s; obtain ⟨x1, x2⟩ := x
          simp [d4, Prod.ext_iff] at h1 h2 ⊢; omega⟩

theorem contact_shape {s₁ s₂ q : Pt} (h₁ : IsAPoint s₁) (h₂ : IsAPoint s₂) (hne : s₁ ≠ s₂)
    (hq : ModAt s₁ q ∧ ModAt s₂ q) (huniq : ∀ x, ModAt s₁ x ∧ ModAt s₂ x → x = q) :
    ∃ k, s₂ = s₁ + sc 4 (d4 k) ∧ q = s₁ + sc 2 (d4 k) := by
  obtain ⟨a, b⟩ := s₁
  obtain ⟨c, d⟩ := s₂
  obtain ⟨qx, qy⟩ := q
  rw [isA_iff] at h₁ h₂
  simp only at h₁ h₂
  have key : ∀ P Q : Pt, P ≠ Q → ModAt (a, b) P ∧ ModAt (c, d) P →
      ModAt (a, b) Q ∧ ModAt (c, d) Q → False :=
    fun P Q hPQ hP hQ => hPQ ((huniq P hP).trans (huniq Q hQ).symm)
  have hbd : (c = a - 4 ∨ c = a - 2 ∨ c = a ∨ c = a + 2 ∨ c = a + 4) ∧
      (d = b - 4 ∨ d = b - 2 ∨ d = b ∨ d = b + 2 ∨ d = b + 4) := by
    simp only [ModAt] at hq; omega
  suffices H : ((c = a + 4 ∧ d = b) ∨ (c = a - 4 ∧ d = b) ∨ (c = a ∧ d = b + 4) ∨
      (c = a ∧ d = b - 4)) ∧ 2 * qx = a + c ∧ 2 * qy = b + d by
    obtain ⟨h | h | h | h, e1, e2⟩ := H
    · exact ⟨0, by simp [sc, d4]; omega⟩
    · exact ⟨2, by simp [sc, d4]; omega⟩
    · exact ⟨1, by simp [sc, d4]; omega⟩
    · exact ⟨3, by simp [sc, d4]; omega⟩
  simp only [ne_eq, Prod.mk.injEq] at hne
  obtain ⟨h1 | h1 | h1 | h1 | h1, h2 | h2 | h2 | h2 | h2⟩ := hbd <;> subst c d
  · simp only [ModAt] at hq; omega
  · simp only [ModAt] at hq; omega
  · simp only [ModAt] at hq; omega
  · simp only [ModAt] at hq; omega
  · simp only [ModAt] at hq; omega
  · simp only [ModAt] at hq; omega
  · exact (key (a - 1, b - 1) (a - 2, b + 0) (by simp) ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩
      ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩).elim
  · exact (key (a - 1, b + 0) (a - 1, b + 1) (by simp) ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩
      ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩).elim
  · exact (key (a - 1, b + 1) (a - 2, b + 0) (by simp) ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩
      ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩).elim
  · simp only [ModAt] at hq; omega
  · simp only [ModAt] at hq; omega
  · exact (key (a + 0, b - 1) (a + 1, b - 1) (by simp) ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩
      ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩).elim
  · simp only [ModAt] at hq; omega
  · exact (key (a + 0, b + 1) (a + 1, b + 1) (by simp) ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩
      ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩).elim
  · simp only [ModAt] at hq; omega
  · simp only [ModAt] at hq; omega
  · exact (key (a + 1, b - 1) (a + 2, b + 0) (by simp) ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩
      ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩).elim
  · exact (key (a + 1, b + 0) (a + 1, b + 1) (by simp) ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩
      ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩).elim
  · exact (key (a + 1, b + 1) (a + 2, b + 0) (by simp) ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩
      ⟨by unfold ModAt; dsimp only; omega, by unfold ModAt; dsimp only; omega⟩).elim
  · simp only [ModAt] at hq; omega
  · simp only [ModAt] at hq; omega
  · simp only [ModAt] at hq; omega
  · simp only [ModAt] at hq; omega
  · simp only [ModAt] at hq; omega
  · simp only [ModAt] at hq; omega

theorem sc4_d4_add_two (k : Fin 4) : sc 4 (d4 (k + 2)) = -sc 4 (d4 k) := by
  rw [d4_add_two]; ext <;> simp [sc]

theorem pair_cases {α : Type*} {s₁ s₂ a b c d : α} (ha : a = s₁ ∨ a = s₂) (hb : b = s₁ ∨ b = s₂)
    (hc : c = s₁ ∨ c = s₂) (hd : d = s₁ ∨ d = s₂) (hab : a ≠ b) (hcd : c ≠ d) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;>
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl⟩
    | exact absurd rfl hab
    | exact absurd rfl hcd

section

variable {R : Finset Tile} {S : Finset Pt} {M : Pt → Finset Tile} {C : Finset (Finset Tile)}

/-- A connector meets exactly two modules, at `s` and `s ± 4e`. -/
theorem contact_diff (hA : IsAssembly R S M C) {K : Finset Tile} (hK : K ∈ C) :
    ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ (∃ k, s₂ = s₁ + sc 4 (d4 k)) ∧
      ∀ s ∈ S, Meets K (M s) → s = s₁ ∨ s = s₂ := by
  obtain ⟨s₁, hs₁, s₂, hs₂, hne, q, p₁, p₂, -, -, -, hX, honly⟩ := hA.contact K hK
  have hm1 := hA.module s₁ hs₁
  have hm2 := hA.module s₂ hs₂
  have hq : ModAt s₁ q ∧ ModAt s₂ q := by
    rw [← inRoom_module hm1, ← inRoom_module hm2]; exact (hX q).2 rfl
  have huniq : ∀ x, ModAt s₁ x ∧ ModAt s₂ x → x = q := by
    intro x hx; rw [← inRoom_module hm1, ← inRoom_module hm2] at hx; exact (hX x).1 hx
  obtain ⟨k, hk, -⟩ := contact_shape hm1.1 hm2.1 hne hq huniq
  exact ⟨s₁, hs₁, s₂, hs₂, hne, ⟨k, hk⟩, honly⟩

theorem joins_diff (hA : IsAssembly R S M C) {K : Finset Tile} (hK : K ∈ C) {a b : Pt}
    (ha : a ∈ S) (hb : b ∈ S) (hJ : Joins M K a b) : ∃ k, b = a + sc 4 (d4 k) := by
  obtain ⟨s₁, -, s₂, -, -, ⟨k, hk⟩, honly⟩ := contact_diff hA hK
  obtain ⟨hab, h1, h2⟩ := hJ
  rcases honly a ha h1 with rfl | rfl <;> rcases honly b hb h2 with rfl | rfl
  · exact absurd rfl hab
  · exact ⟨k, hk⟩
  · exact ⟨k + 2, by rw [hk, sc4_d4_add_two]; abel⟩
  · exact absurd rfl hab

theorem meets_of_diff (hA : IsAssembly R S M C) {a b : Pt} (ha : a ∈ S) (hb : b ∈ S) {k : Fin 4}
    (hk : b = a + sc 4 (d4 k)) : Meets (M a) (M b) := by
  refine ⟨a + sc 2 (d4 k), (inRoom_module (hA.module a ha) _).2 ?_,
    (inRoom_module (hA.module b hb) _).2 ?_⟩ <;> subst hk <;> obtain ⟨x, y⟩ := a <;>
    fin_cases k <;> unfold ModAt <;> simp [sc, d4] <;> omega

end

/-- Necessity: the graph of an assembly is connected and an induced subgraph of the grid. -/
theorem graphNecessity : GraphNecessity := by
  intro V G ⟨R, S, M, C, hA, φ, ψ, hφψ⟩
  have adj_of_joins : ∀ {a b : Pt} (ha : a ∈ S) (hb : b ∈ S) {K : Finset Tile}, K ∈ C →
      Joins M K a b → G.Adj (φ.symm ⟨a, ha⟩) (φ.symm ⟨b, hb⟩) := by
    intro a b ha hb K hK hJ
    obtain ⟨s₁, -, s₂, -, -, -, honly⟩ := contact_diff hA hK
    have key : ∀ e : G.edgeSet, (ψ e).1 = K → G.Adj (φ.symm ⟨a, ha⟩) (φ.symm ⟨b, hb⟩) := by
      rintro ⟨z, hz⟩ he
      induction z using Sym2.ind with
      | h x y =>
        have hxy : G.Adj x y := (SimpleGraph.mem_edgeSet _).1 hz
        obtain ⟨hmx, hmy⟩ := hφψ ⟨s(x, y), hz⟩ x y rfl
        rw [he] at hmx hmy
        have hne : (φ x).1 ≠ (φ y).1 := fun h => hxy.ne (φ.injective (Subtype.ext h))
        have back : ∀ (v : V) {c : Pt} (hc : c ∈ S), (φ v).1 = c → v = φ.symm ⟨c, hc⟩ :=
          fun v c hc h => by rw [Equiv.eq_symm_apply]; exact Subtype.ext h
        rcases pair_cases (honly a ha hJ.2.1) (honly b hb hJ.2.2) (honly _ (φ x).2 hmx)
          (honly _ (φ y).2 hmy) hJ.1 hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← back x ha h1, ← back y hb h2]; exact hxy
        · rw [← back x hb h1, ← back y ha h2]; exact hxy.symm
    exact key (ψ.symm ⟨K, hK⟩) (by simp)
  obtain ⟨s₀, hs₀⟩ := hA.nonempty
  have hdiv : ∀ s ∈ S, (s.1 - s₀.1) % 4 = 0 ∧ (s.2 - s₀.2) % 4 = 0 := by
    intro s hs
    have h := hA.connected s₀ hs₀ s hs
    clear hs
    induction h with
    | refl => simp
    | tail _ hbc ih =>
      obtain ⟨hb, hc, K, hK, hJ⟩ := hbc
      obtain ⟨k, rfl⟩ := joins_diff hA hK hb hc hJ
      fin_cases k <;> simp [sc, d4] <;> omega
  let f : V → ℤ × ℤ := fun x => (((φ x).1.1 - s₀.1) / 4, ((φ x).1.2 - s₀.2) / 4)
  have hf : ∀ x, (φ x).1 = s₀ + sc 4 (f x) := by
    intro x
    have := hdiv _ (φ x).2
    ext <;> simp [f, sc] <;> omega
  have : Nonempty V := ⟨φ.symm ⟨s₀, hs₀⟩⟩
  refine ⟨⟨fun x y => ?_⟩, f, fun x y h => ?_, fun x y => ?_⟩
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    have key : ∀ s, Relation.ReflTransGen
        (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ K ∈ C, Joins M K a b) (φ x).1 s →
        ∀ hs : s ∈ S, Relation.ReflTransGen G.Adj x (φ.symm ⟨s, hs⟩) := by
      intro s h
      induction h with
      | refl =>
        intro hs
        have : φ.symm ⟨(φ x).1, hs⟩ = x := by simp
        rw [this]
      | tail _ hbc ih =>
        intro hs
        obtain ⟨hb, -, K, hK, hJ⟩ := hbc
        exact (ih hb).tail (adj_of_joins hb hs hK hJ)
    have := key _ (hA.connected _ (φ x).2 _ (φ y).2) (φ y).2
    simpa using this
  · apply φ.injective
    apply Subtype.ext
    rw [hf x, hf y, h]
  · constructor
    · intro hxy
      obtain ⟨hmx, hmy⟩ := hφψ ⟨s(x, y), (SimpleGraph.mem_edgeSet _).2 hxy⟩ x y rfl
      have hne : (φ x).1 ≠ (φ y).1 := fun h => hxy.ne (φ.injective (Subtype.ext h))
      obtain ⟨k, hk⟩ := joins_diff hA (ψ _).2 (φ x).2 (φ y).2 ⟨hne, hmx, hmy⟩
      rw [gridAdj_iff]
      refine ⟨k, ?_⟩
      rw [hf x, hf y, add_assoc, ← sc_add] at hk
      exact sc4_inj (add_left_cancel hk)
    · intro hg
      obtain ⟨k, hk⟩ := (gridAdj_iff _ _).1 hg
      have hd : (φ y).1 = (φ x).1 + sc 4 (d4 k) := by rw [hf x, hf y, hk, sc_add]; abel
      have hne : (φ x).1 ≠ (φ y).1 := by
        rw [hf x, hf y, hk]
        intro h
        exact sc4_ne (f x) k (add_left_cancel h)
      obtain ⟨K, hK, hJ⟩ := hA.no_other_mm _ (φ x).2 _ (φ y).2 hne
        (meets_of_diff hA (φ x).2 (φ y).2 hd)
      have := adj_of_joins (φ x).2 (φ y).2 hK hJ
      simpa using this

end Assembly
end UnilluminableRooms
