import Watson.DelayPairs

/-!
# Rank sequences of the two symmetric lifts

Use unordered edges so that columns with the same support do not
give repeated neighborhoods. The comparator has a fooling set the
size of the entire canonical partition, in every power.
-/
namespace Watson.Delay.Pair
open Fintype
open scoped Classical
variable {V : Type}

abbrev Point (V : Type) := Option V × K V

def lift (D : K V → Finset V) (x y : Point V) := inc D x.1 y.2 ∧ inc D y.1 x.2

lemma sym (D : K V → Finset V) (k : ℕ) : symmetric (power (lift D) k) :=
  fun _ _ => ⟨fun h i => (h i).symm,fun h i => (h i).symm⟩

def orig (V : Type) (e : K V) := e.val
noncomputable def forget (e : Edge V) : K V := edge e.val.1 e.val.2 e.property

lemma onto (s : K V) : ∃ e, forget e = s := by
  obtain ⟨x,y,h,e⟩ := Finset.card_eq_two.mp s.property
  exact ⟨⟨(x,y),h⟩,Subtype.ext e.symm⟩

lemma literal (r : Option V) (e : Edge V) :
    inc (orig V) r (forget e) ↔ (graph V).inc r e := by
  cases r <;> simp [inc,orig,forget,edge,Edges.inc,graph]

lemma identity (x y : Mixed.Point V) :
    lift (orig V) (x.1,forget x.2) (y.1,forget y.2) ↔ Mixed.square V x y :=
  and_congr (literal _ _) (literal _ _)

lemma orig_common (V : Type) : commonNeighbor (lift (orig V)) := by
  rintro ⟨r,u⟩ ⟨s,v⟩
  obtain ⟨e,rfl⟩ := onto u
  obtain ⟨d,rfl⟩ := onto v
  obtain ⟨z,hx,hy⟩ := Mixed.mutual_square V 1 (fun _ => (r,e)) (fun _ => (s,d))
  exact ⟨_,(identity (r,e) (z 0)).mpr (hx 0),(identity (s,d) (z 0)).mpr (hy 0)⟩

lemma comp_common (p : Four V) : commonNeighbor (lift (change p)) := by
  intro x y
  obtain ⟨e,h,g⟩ := pairwise p x.1 y.1
  exact ⟨(none,e),⟨h,by simp [inc]⟩,g,by simp [inc]⟩

lemma lift_inj (D : K V → Finset V) (hd : Function.Injective D)
    (hr : Function.Injective (inc D)) (hc : commonNeighbor (lift D)) :
    Function.Injective (lift D) := by
  rintro ⟨r,e⟩ ⟨s,f⟩ h
  have eq (u b) : (inc D r b ∧ inc D u e) ↔ (inc D s b ∧ inc D u f) :=
    (congrFun h (u,b)).to_iff
  obtain ⟨⟨u,b⟩,⟨a,_⟩,g,_⟩ := hc (r,e) (s,f)
  apply Prod.ext
  · exact hr (funext fun c => propext (by simpa [inc] using eq none c))
  · apply Subtype.ext
    have ef := hd (show D e = D f by
      ext x
      have he : inc D r b := a
      have hf : inc D s b := g
      simpa [he,hf,show inc D (some x) e ↔ x ∈ D e by simp [inc],
        show inc D (some x) f ↔ x ∈ D f by simp [inc]] using eq (some x) b)
    exact congrArg Subtype.val ef

lemma comp_inj (p : Four V) : Function.Injective (lift (change p)) := by
  refine lift_inj _ (injective p) ?_ (comp_common p)
  intro r s h
  exact fool p r s (by rw [h]; exact hits p s) (by rw [← h]; exact hits p r)

lemma pow_inj {X : Type} (A : X → X → Prop) (ha : Function.Injective A)
    (hc : commonNeighbor A) (k : ℕ) : Function.Injective (power A k) := by
  intro x y h
  obtain ⟨z,hx,hy⟩ := common_power hc k x y
  funext i
  apply ha
  funext a
  have test (r : Fin k → X) (hr : power A k r z) :
      power A k r (Function.update z i a) ↔ A (r i) a := by
    constructor
    · exact fun t => by simpa using t i
    · intro h j
      by_cases hj : j = i
      · subst j; simpa using h
      · simpa [Function.update_of_ne hj] using hr j
  rw [← test x hx,← test y hy,h]

variable [Fintype V]

lemma orig_inj (hn : 3 ≤ card V) : Function.Injective (lift (orig V)) := by
  refine lift_inj _ (fun _ _ h => Subtype.ext h) ?_ (orig_common V)
  have aux (r s : Option V) (h : inc (orig V) r = inc (orig V) s) : s = none ∨ s = r := by
    let t : Row V 1 := fun _ => s
    obtain ⟨c,hc,g⟩ := solo (fun _ : Fin 1 => r) {t} (by simpa using hn)
    have hs : entry t c := fun i => (literal s _).mp (by rw [← h]; exact (literal _ _).mpr (hc i))
    exact g t (by simp) hs 0
  exact fun r s h => by have := aux r s h; have := aux s r h.symm; grind

lemma orig_rank (V : Type) [Fintype V] (k : ℕ) :
    binaryRank (power (lift (orig V)) k) = binaryRank (power (Mixed.square V) k) := by
  choose f hf using (onto (V := V))
  let i (x : Point V) : Mixed.Point V := (x.1,f x.2)
  let j (x : Mixed.Point V) : Point V := (x.1,forget x.2)
  apply le_antisymm
  · apply pull (fun x => i ∘ x) (fun y => i ∘ y)
    intro x y
    apply forall_congr'
    intro l
    simpa [i,hf] using identity (i (x l)) (i (y l))
  · exact pull (fun x => j ∘ x) (fun y => j ∘ y)
      (fun _ _ => forall_congr' fun _ => (identity _ _).symm)

lemma comp_rank (p : Four V) (k : ℕ) :
    binaryRank (power (lift (change p)) k) = ((card V + 1)^2)^k := by
  let I := Fin k → Option V × Option V
  have hi : card I = ((card V + 1)^2)^k := by simp [I,pow_two]
  rw [← hi]
  apply le_antisymm
  · refine rank_le ⟨I,inferInstance,
      fun q x => ∀ i, (q i).1 = (x i).1 ∧ inc (change p) (q i).2 (x i).2,
      fun q y => ∀ i, (q i).2 = (y i).1 ∧ inc (change p) (q i).1 (y i).2,le_rfl,?_,?_⟩
    · intro q x y hx hy i
      exact ⟨(hx i).1 ▸ (hy i).2,(hy i).1 ▸ (hx i).2⟩
    · intro x y h
      exact ⟨fun i => ((x i).1,(y i).1),⟨fun i => ⟨rfl,(h i).2⟩,fun i => ⟨rfl,(h i).1⟩⟩,
        fun q hq => funext fun i => Prod.ext (hq.1 i).1 (hq.2 i).1⟩
  · obtain ⟨ι,fi,R,C,hc,ho,hu⟩ := rank_attained (power (lift (change p)) k)
    let x (a : I) (i : Fin k) : Point V := ((a i).1, mark p (a i).2)
    let y (a : I) (i : Fin k) : Point V := ((a i).2, mark p (a i).1)
    choose q hq using fun a : I => (hu (x a) (y a) (fun i => ⟨hits p _,hits p _⟩)).exists
    have inj : Function.Injective q := by
      intro a b h
      have u := ho (q a) (x a) (y b) (hq a).1 (h.symm ▸ (hq b).2)
      have v := ho (q b) (x b) (y a) (hq b).1 (h ▸ (hq a).2)
      exact funext fun i => Prod.ext (fool p _ _ (u i).1 (v i).1) (fool p _ _ (v i).2 (u i).2)
    exact (card_le_of_injective _ inj).trans hc

end Watson.Delay.Pair
