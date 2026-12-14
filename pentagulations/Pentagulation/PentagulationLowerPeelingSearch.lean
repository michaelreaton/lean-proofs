import Pentagulation.PentagulationLowerProfiles

/-!
# Membership lemmas for the peeling search

`fans`, `splits`, `segments` and `fill` are private to
`PentagulationLowerProfiles`; they are reached here with `open private`, and
their structures are handled through their constructors only. The lemmas say
which fans and splits the search enumerates, so that a geometric peeling of a
disk can be matched with one accepting branch of `step`.
-/

namespace Pentagulation.LowerProfiles

open private selections interval fans splits fill Segment Fan Split VertexCode.radialCost
  VertexCode.tagged Segment.mk Split.mk Fan.mk from Pentagulation.PentagulationLowerProfiles
open private Pentagulation.LowerProfiles.segments
  from Pentagulation.PentagulationLowerProfiles

namespace PeelingSearch

/-- A loop body that always continues and only adds elements. -/
def Grows {α β : Type} (f : α → List β → Id (ForInStep (List β))) : Prop :=
  ∀ a acc, f a acc = pure (ForInStep.yield (Id.run (f a acc)).value) ∧
    ∀ y ∈ acc, y ∈ (Id.run (f a acc)).value

theorem forIn_keeps {α β : Type} {f : α → List β → Id (ForInStep (List β))} (hf : Grows f)
    (xs : List α) (init : List β) (y : β) (hy : y ∈ init) : y ∈ Id.run (forIn xs init f) := by
  induction xs generalizing init with
  | nil => simpa using hy
  | cons a as ih =>
    rw [List.forIn_cons, (hf a init).1]
    exact ih _ ((hf a init).2 y hy)

theorem forIn_hit {α β : Type} {f : α → List β → Id (ForInStep (List β))} (hf : Grows f)
    (xs : List α) (init : List β) (a : α) (ha : a ∈ xs) (y : β)
    (hy : ∀ acc, y ∈ (Id.run (f a acc)).value) :
    y ∈ Id.run (forIn xs init f) := by
  induction xs generalizing init with
  | nil => simp at ha
  | cons b bs ih =>
    rw [List.forIn_cons, (hf b init).1]
    rcases List.mem_cons.mp ha with rfl | hb
    · exact forIn_keeps hf bs _ y (hy init)
    · exact ih _ hb

theorem mem_selections {α : Type} : ∀ {xs ys : List α}, ys.Sublist xs → ys ∈ selections xs ys.length
  | _, _, .slnil => by simp [selections]
  | _, _, .cons a h => by
    rename_i l₁ l₂
    cases l₁ with
    | nil => simp [selections]
    | cons b bs =>
      simp only [List.length_cons, selections, List.mem_append, List.mem_map]
      exact Or.inr (by simpa using mem_selections h)
  | _, _, .cons_cons a h => by
    simp only [List.length_cons, selections, List.mem_append, List.mem_map]
    exact Or.inl ⟨_, mem_selections h, rfl⟩

theorem mem_interval {lo hi x : ℕ} : x ∈ interval lo hi ↔ lo ≤ x ∧ x < hi := by
  simp only [interval, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h₁, h₂⟩; exact ⟨x - lo, by omega, by omega⟩


/-- The child profile that `splits` builds for a chosen end code and surplus. -/
def splitChild (m n : List ℕ) (left ending spent : ℕ) : Profile :=
  ⟨left :: m ++ ending :: n, spent⟩

def single (m n : List ℕ) : Bool := m.isEmpty && n.isEmpty

def childInside (m n : List ℕ) (left ending spent : ℕ) : ℕ :=
  if single m n then 0 else (splitChild m n left ending spent).inside

theorem mem_splits (m n : List ℕ) (r : ℕ) (last : Bool) (left budget inside ending spent : ℕ)
    (hmin : (if single m n then 1 else 2) ≤ left / 2)
    (hsingle : single m n = true → left / 2 = 1)
    (hend : ending ∈ (if last then [r] else
      (interval (if single m n then 1 else 2) (r / 2)).map (fun d => 2 * d + r % 2)))
    (hend1 : single m n = true → ending / 2 = 1)
    (hspent : spent < (if single m n then 1 else budget + 1))
    (hv : single m n = false →
      4 * (splitChild m n left ending spent).rim.length ≤
        (splitChild m n left ending spent).verticesBeforeSubtraction)
    (ht : childInside m n left ending spent ≤ inside)
    (hlast : last = true → childInside m n left ending spent = inside ∧ spent = budget) :
    Split.mk (splitChild m n left ending spent) (r - ending + r % 2) (budget - spent)
      (inside - childInside m n left ending spent) ∈
      splits (Segment.mk m n r) last left budget inside := by
  unfold childInside at *
  simp only [single, splitChild] at *
  simp only [splits]
  rw [if_neg (by
    cases h : (m.isEmpty && n.isEmpty) <;> simp_all <;> omega)]
  have grow₂ (e : ℕ) : Grows (fun (spent : ℕ) (__s : List Split) =>
      (if (!(m.isEmpty && n.isEmpty) && decide
          (({ rim := left :: m ++ e :: n, surplus := spent } : Profile).verticesBeforeSubtraction <
            4 * (left :: m ++ e :: n).length)) = true then pure (ForInStep.yield __s)
        else if (decide ((if (m.isEmpty && n.isEmpty) = true then 0 else
            ({ rim := left :: m ++ e :: n, surplus := spent } : Profile).inside) ≤ inside) &&
            (!last || ((if (m.isEmpty && n.isEmpty) = true then 0 else
            ({ rim := left :: m ++ e :: n, surplus := spent } : Profile).inside) == inside &&
              spent == budget))) = true then
          pure (ForInStep.yield (Split.mk ⟨left :: m ++ e :: n, spent⟩ (r - e + r % 2)
            (budget - spent) (inside - (if (m.isEmpty && n.isEmpty) = true then 0 else
              ({ rim := left :: m ++ e :: n, surplus := spent } : Profile).inside)) :: __s))
        else pure (ForInStep.yield __s) : Id (ForInStep (List Split)))) := by
    intro b acc'
    dsimp only
    split_ifs <;> first
      | exact ⟨rfl, fun y hy => hy⟩
      | exact ⟨rfl, fun y hy => List.mem_cons_of_mem _ hy⟩
  have grow₁ : Grows (fun (e : ℕ) (__s : List Split) =>
      (if (m.isEmpty && n.isEmpty && e / 2 != 1) = true then pure (ForInStep.yield __s)
        else do
          let __s ← forIn (List.range (if (m.isEmpty && n.isEmpty) = true then 1 else budget + 1)) __s
            (fun (spent : ℕ) (__s : List Split) =>
      (if (!(m.isEmpty && n.isEmpty) && decide
          (({ rim := left :: m ++ e :: n, surplus := spent } : Profile).verticesBeforeSubtraction <
            4 * (left :: m ++ e :: n).length)) = true then pure (ForInStep.yield __s)
        else if (decide ((if (m.isEmpty && n.isEmpty) = true then 0 else
            ({ rim := left :: m ++ e :: n, surplus := spent } : Profile).inside) ≤ inside) &&
            (!last || ((if (m.isEmpty && n.isEmpty) = true then 0 else
            ({ rim := left :: m ++ e :: n, surplus := spent } : Profile).inside) == inside &&
              spent == budget))) = true then
          pure (ForInStep.yield (Split.mk ⟨left :: m ++ e :: n, spent⟩ (r - e + r % 2)
            (budget - spent) (inside - (if (m.isEmpty && n.isEmpty) = true then 0 else
              ({ rim := left :: m ++ e :: n, surplus := spent } : Profile).inside)) :: __s))
        else pure (ForInStep.yield __s) : Id (ForInStep (List Split))))
          pure (ForInStep.yield __s) : Id (ForInStep (List Split)))) := by
    intro e acc
    dsimp only
    split
    · exact ⟨rfl, fun y hy => hy⟩
    · exact ⟨rfl, fun y hy => forIn_keeps (grow₂ e) _ acc y hy⟩
  apply forIn_hit grow₁ _ _ ending hend
  intro acc
  have hne : ((m.isEmpty && n.isEmpty && ending / 2 != 1) = true) = False := by
    cases h : (m.isEmpty && n.isEmpty) <;> simp_all
  simp only [hne, if_false]
  apply forIn_hit (grow₂ ending) _ _ spent (List.mem_range.mpr hspent)
  intro acc'
  have hne' : ((!(m.isEmpty && n.isEmpty) && decide
      (({ rim := left :: m ++ ending :: n, surplus := spent } : Profile).verticesBeforeSubtraction <
        4 * (left :: m ++ ending :: n).length)) = true) = False := by
    cases h : (m.isEmpty && n.isEmpty) <;> simp_all
  have hc : (decide ((if (m.isEmpty && n.isEmpty) = true then 0 else
          ({ rim := left :: m ++ ending :: n, surplus := spent } : Profile).inside) ≤ inside) &&
          (!last || ((if (m.isEmpty && n.isEmpty) = true then 0 else
          ({ rim := left :: m ++ ending :: n, surplus := spent } : Profile).inside) == inside &&
            spent == budget))) = true := by
    cases hl : last
    · simpa using ht
    · obtain ⟨h1, h2⟩ := hlast hl
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht h1 ⊢
      exact ⟨ht, h1, h2⟩
  simp only [hne', if_false, hc, if_true]
  exact List.mem_cons_self

theorem fill_nil (accepts : Profile → Bool) (left : ℕ) : fill accepts [] left 0 0 = true := by
  simp [fill]

theorem fill_cons (accepts : Profile → Bool) (seg : Segment) (rest : List Segment)
    (left budget inside : ℕ) (c : Profile) (nl b i : ℕ)
    (hsp : Split.mk c nl b i ∈ splits seg rest.isEmpty left budget inside)
    (ha : accepts c = true) (hf : fill accepts rest nl b i = true) :
    fill accepts (seg :: rest) left budget inside = true := by
  simp only [fill, List.any_eq_true, Bool.and_eq_true]
  exact ⟨_, hsp, ha, hf⟩

def segOf (old omits : List ℕ) (l r : ℕ × ℕ) : Segment :=
  Segment.mk ((old.drop (l.2 + 1)).take (r.2 - l.2 - 1))
    ((interval (l.1 + 1) r.1).reverse.map fun x => 10 - VertexCode.radialCost (!omits.contains x))
    (old[r.2]! - VertexCode.radialCost (!omits.contains r.1))

def segList (old omits : List ℕ) : List (ℕ × ℕ) → List Segment
  | l :: r :: rest => segOf old omits l r :: segList old omits (r :: rest)
  | _ => []

def badPair (old : List ℕ) (l r : ℕ × ℕ) : Bool :=
  r.1 == l.1 + 1 && r.2 != l.2 + 1 && VertexCode.tagged old[l.2]! && VertexCode.tagged old[r.2]!

def NoBad (old : List ℕ) : List (ℕ × ℕ) → Prop
  | l :: r :: rest => badPair old l r = false ∧ NoBad old (r :: rest)
  | _ => True

theorem segments_eq (old omits : List ℕ) :
    ∀ joints, NoBad old joints →
      Pentagulation.LowerProfiles.segments old omits joints =
        some (segList old omits joints)
  | [], _ => by simp [Pentagulation.LowerProfiles.segments, segList]
  | [_], _ => by simp [Pentagulation.LowerProfiles.segments, segList]
  | (u, i) :: (w, j) :: rest, h => by
    have ih := segments_eq old omits ((w, j) :: rest) h.2
    have hb := h.1
    simp only [badPair] at hb
    simp only [Pentagulation.LowerProfiles.segments, ih, segList, segOf,
      Option.bind_eq_bind, Option.bind_some]
    rw [if_neg (by simpa using hb)]

theorem mem_fans (p : Profile) (spent : ℕ) (omits : List ℕ) (reused : ℕ)
    (shared oldShared : List ℕ) (parts : List Segment)
    (h1 : spent ≤ p.surplus)
    (h2 : omits ∈ selections (interval 1 (p.rim.head! / 2 - 2 + spent + 1)) spent)
    (h3 : p.rim.head! / 2 - 2 + spent - p.inside ≤ reused)
    (h4 : reused ≤ ((interval 1 (p.rim.head! / 2 - 2 + spent + 1)).filter fun j =>
        !(VertexCode.tagged p.rim.head! && !omits.contains j &&
          p.rim.tail.all VertexCode.tagged)).length)
    (h4' : reused ≤ p.rim.tail.length - 1 - 1)
    (h5 : shared ∈ selections ((interval 1 (p.rim.head! / 2 - 2 + spent + 1)).filter fun j =>
        !(VertexCode.tagged p.rim.head! && !omits.contains j &&
          p.rim.tail.all VertexCode.tagged)) reused)
    (h6 : oldShared ∈ selections (interval 1 (p.rim.tail.length - 1)) reused)
    (h7 : (shared.zip oldShared).any (fun x => VertexCode.tagged p.rim.head! &&
        !omits.contains x.1 && VertexCode.tagged p.rim.tail[x.2]!) = false)
    (h8 : Pentagulation.LowerProfiles.segments p.rim.tail omits
        ((0, 0) :: shared.zip oldShared ++ [(p.rim.head! / 2 - 2 + spent + 1, p.rim.tail.length - 1)]) =
          some parts) :
    Fan.mk parts (p.rim.tail.head! - 2) (p.surplus - spent)
      (p.inside + reused - (p.rim.head! / 2 - 2 + spent)) ∈ fans p := by
  simp only [fans]
  apply forIn_hit
      (by intro _a _acc; dsimp only; (repeat' split); all_goals first | exact ⟨rfl, fun _y hy => hy⟩ | exact ⟨rfl, fun _y hy => List.mem_cons_of_mem _ hy⟩ | exact ⟨rfl, fun _y hy => forIn_keeps (by intro _a _acc; dsimp only; (repeat' split); all_goals first | exact ⟨rfl, fun _y hy => hy⟩ | exact ⟨rfl, fun _y hy => List.mem_cons_of_mem _ hy⟩ | exact ⟨rfl, fun _y hy => forIn_keeps (by intro _a _acc; dsimp only; (repeat' split); all_goals first | exact ⟨rfl, fun _y hy => hy⟩ | exact ⟨rfl, fun _y hy => List.mem_cons_of_mem _ hy⟩ | exact ⟨rfl, fun _y hy => forIn_keeps (by intro _a _acc; dsimp only; (repeat' split); all_goals first | exact ⟨rfl, fun _y hy => hy⟩ | exact ⟨rfl, fun _y hy => List.mem_cons_of_mem _ hy⟩ | exact ⟨rfl, fun _y hy => forIn_keeps (by intro _a _acc; dsimp only; (repeat' split); all_goals first | exact ⟨rfl, fun _y hy => hy⟩ | exact ⟨rfl, fun _y hy => List.mem_cons_of_mem _ hy⟩) _ _ _ hy⟩) _ _ _ hy⟩) _ _ _ hy⟩) _ _ _ hy⟩)
      _ _ spent (List.mem_range.mpr (by omega))
  intro acc
  apply forIn_hit
      (by intro _a _acc; dsimp only; (repeat' split); all_goals first | exact ⟨rfl, fun _y hy => hy⟩ | exact ⟨rfl, fun _y hy => List.mem_cons_of_mem _ hy⟩ | exact ⟨rfl, fun _y hy => forIn_keeps (by intro _a _acc; dsimp only; (repeat' split); all_goals first | exact ⟨rfl, fun _y hy => hy⟩ | exact ⟨rfl, fun _y hy => List.mem_cons_of_mem _ hy⟩ | exact ⟨rfl, fun _y hy => forIn_keeps (by intro _a _acc; dsimp only; (repeat' split); all_goals first | exact ⟨rfl, fun _y hy => hy⟩ | exact ⟨rfl, fun _y hy => List.mem_cons_of_mem _ hy⟩ | exact ⟨rfl, fun _y hy => forIn_keeps (by intro _a _acc; dsimp only; (repeat' split); all_goals first | exact ⟨rfl, fun _y hy => hy⟩ | exact ⟨rfl, fun _y hy => List.mem_cons_of_mem _ hy⟩) _ _ _ hy⟩) _ _ _ hy⟩) _ _ _ hy⟩)
      _ _ omits h2
  intro acc
  apply forIn_hit
      (by intro _a _acc; dsimp only; (repeat' split); all_goals first | exact ⟨rfl, fun _y hy => hy⟩ | exact ⟨rfl, fun _y hy => List.mem_cons_of_mem _ hy⟩ | exact ⟨rfl, fun _y hy => forIn_keeps (by intro _a _acc; dsimp only; (repeat' split); all_goals first | exact ⟨rfl, fun _y hy => hy⟩ | exact ⟨rfl, fun _y hy => List.mem_cons_of_mem _ hy⟩ | exact ⟨rfl, fun _y hy => forIn_keeps (by intro _a _acc; dsimp only; (repeat' split); all_goals first | exact ⟨rfl, fun _y hy => hy⟩ | exact ⟨rfl, fun _y hy => List.mem_cons_of_mem _ hy⟩) _ _ _ hy⟩) _ _ _ hy⟩)
      _ _ reused (mem_interval.mpr ⟨h3, by omega⟩)
  intro acc
  apply forIn_hit
      (by intro _a _acc; dsimp only; (repeat' split); all_goals first | exact ⟨rfl, fun _y hy => hy⟩ | exact ⟨rfl, fun _y hy => List.mem_cons_of_mem _ hy⟩ | exact ⟨rfl, fun _y hy => forIn_keeps (by intro _a _acc; dsimp only; (repeat' split); all_goals first | exact ⟨rfl, fun _y hy => hy⟩ | exact ⟨rfl, fun _y hy => List.mem_cons_of_mem _ hy⟩) _ _ _ hy⟩)
      _ _ shared h5
  intro acc
  apply forIn_hit
      (by intro _a _acc; dsimp only; (repeat' split); all_goals first | exact ⟨rfl, fun _y hy => hy⟩ | exact ⟨rfl, fun _y hy => List.mem_cons_of_mem _ hy⟩)
      _ _ oldShared h6
  intro acc
  rw [if_neg (by simpa using h7)]
  simp only [h8]
  exact List.mem_cons_self

theorem step_true (accepts : Profile → Bool) (p : Profile) (hv : p.viable = true)
    (parts : List Segment) (l b i : ℕ) (hf : Fan.mk parts l b i ∈ fans p)
    (hfill : fill accepts parts l b i = true) : step accepts p = true := by
  simp only [step, hv, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
  exact Or.inr ⟨_, hf, hfill⟩

end PeelingSearch

end Pentagulation.LowerProfiles
