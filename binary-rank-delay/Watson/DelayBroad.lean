import Watson.DelaySamples

/-!
# Broad rectangles in a matrix times its transpose

Every nonzero block is indexed by two words. Within a block the support
is a Cartesian product of two families of incident columns. Call a
rectangle broad at its principal block if on each side it meets more
than half of every sample. Broad rectangles overlapping a given row
can be distinguished by the shape of one word and the other word.
-/
namespace Watson.Delay.Mixed
open Fintype
open scoped Classical
variable {V Q : Type} {k L : ℕ}

abbrev Node (V : Type) (k : ℕ) := Row V k × Col V k
abbrev Block (V : Type) (k : ℕ) := Row V k × Row V k
abbrev Side (V Q : Type) (k : ℕ) := Q → Node V k → Prop

def cross (x y : Node V k) := entry x.1 y.2 ∧ entry y.1 x.2
def below (z w : Block V k) := sub z.1 w.1 ∧ sub z.2 w.2
lemma refl (z : Block V k) : below z z := ⟨fun _ => .inr rfl,fun _ => .inr rfl⟩

lemma below_eq {z w : Block V k} (a : below z w) (b : below w z) : z = w :=
  Prod.ext (antisymm a.1 b.1) (antisymm a.2 b.2)

lemma transit {z w y : Block V k} (a : below z w) (b : below w y) : below z y := by
  have aux {r s t : Row V k} (h : sub r s) (g : sub s t) : sub r t := by
    intro i
    rcases h i with e|e
    · exact .inl e
    · rw [e]
      exact g i
  exact ⟨aux a.1 b.1,aux a.2 b.2⟩

variable (R C : Side V Q k)

def touch (q : Q) (z : Block V k) := (∃ e, R q (z.1,e)) ∧ ∃ c, C q (z.2,c)
def main (q : Q) (z : Block V k) := touch R C q z ∧ ∀ w, touch R C q w → below w z
def many (L : ℕ) (q : Q) (u v : Row V k) :=
  ∀ T : Fin L → Col V k, sample u T → L < 2 * card {i // C q (v,T i)}
def broad (L : ℕ) (q : Q) (z : Block V k) :=
  main R C q z ∧ many C L q z.1 z.2 ∧ many R L q z.2 z.1

def thin (L : ℕ) (u v : Row V k) (e c : Col V k) :=
  ∃ q r s, broad R C L q (r,s) ∧ R q (u,e) ∧ C q (v,c) ∧ r ≠ u

variable {R C}

lemma flip (hp : Partition cross Q R C) : Partition cross Q C R := by
  refine ⟨fun q x y hx hy => (hp.1 q y x hy hx).symm,?_⟩
  intro x y h
  obtain ⟨q,hq,hu⟩ := hp.2 y x h.symm
  exact ⟨q,hq.symm,fun p hh => hu p hh.symm⟩

lemma reverse {q : Q} {z : Block V k} (h : broad R C L q z) :
    broad C R L q z.swap :=
  ⟨⟨h.1.1.symm,fun w hw => (h.1.2 w.swap hw.symm).symm⟩,h.2.2,h.2.1⟩

lemma visible (hp : Partition cross Q R C) {q : Q} {u v : Row V k} {e c : Col V k}
    (hu : R q (u,e)) (hv : C q (v,c)) {z} (ht : touch R C q z) :
    entry z.1 c ∧ entry z.2 e :=
  ⟨(hp.1 q _ _ ht.1.choose_spec hv).1,(hp.1 q _ _ hu ht.2.choose_spec).2⟩

private lemma common {P T : Fin L → Prop}
    (a : L < 2 * card {i // P i}) (b : L < 2 * card {i // T i}) :
    ∃ i, P i ∧ T i := by
  by_contra! h
  have h1 : card {i // P i} ≤ card {i // ¬T i} := by
    apply card_le_of_injective (fun i => ⟨i.val,h i.val i.property⟩)
    exact fun i j e => Subtype.ext (congrArg (fun a : {i // ¬T i} => a.val) e)
  rw [card_subtype_compl,card_fin] at h1
  omega

lemma same [Fintype V] (hp : Partition cross Q R C) (hn : 2*L ≤ card V)
    {q p : Q} {r s a u : Row V k} {e : Col V k}
    (h : broad R C L q (r,s)) (g : broad R C L p (a,s))
    (hq : R q (u,e)) (hp' : R p (u,e)) (he : shape r = shape a) : q = p := by
  obtain ⟨T,h1,h2⟩ := shared hn he
  obtain ⟨i,hi,hj⟩ := common (h.2.1 _ h1) (g.2.1 _ h2)
  exact (hp.2 _ _ (hp.1 _ _ _ hq hi)).unique ⟨hq,hi⟩ ⟨hp',hj⟩

noncomputable def label (e : Col V k) (s : Row V k) (l : Fin k) : Fin 3 :=
  if s l = none then 0 else if s l = some (e l).val.1 then 1 else 2

lemma decode {s t : Row V k} {e} (hs : entry s e) (ht : entry t e)
    (h : label e s = label e t) : s = t := by
  funext i
  have hh := congrFun h i
  unfold label at hh
  have a := hs i
  have b := ht i
  change s i = none ∨ s i = some (e i).val.1 ∨ s i = some (e i).val.2 at a
  change t i = none ∨ t i = some (e i).val.1 ∨ t i = some (e i).val.2 at b
  split_ifs at hh <;> first | contradiction | grind

def cap (k : ℕ) := 2^k * 3^k

theorem thin_bound [Fintype V] (hp : Partition cross Q R C) (hn : 2*L ≤ card V)
    {u : Row V k} {T : Fin L → Col V k} (h : sample u T) (v : Row V k) (e : Col V k) :
    card {i // thin R C L u v e (T i)} ≤ cap k := by
  let I := {i // thin R C L u v e (T i)}
  choose q r s hh using fun i : I => i.property
  let f (i : I) := (shape (r i),label e (s i))
  have inj : Function.Injective f := by
    intro i j he
    obtain ⟨bi,ri,ci,ni⟩ := hh i
    obtain ⟨bj,rj,cj,_⟩ := hh j
    have vi := visible hp ri ci bi.1.1
    have vj := visible hp rj cj bj.1.1
    have es : s i = s j := decode vi.2 vj.2 (congrArg Prod.snd he)
    rw [← es] at bj
    have eq := same hp hn bi bj ri rj (congrArg Prod.fst he)
    rw [← eq] at cj
    have hu := (bi.1.2 (u,v) ⟨⟨e,ri⟩,T i,ci⟩).1
    exact Subtype.ext (by_contra fun ne =>
      ni (h.2 _ hu i j vi.1 (visible hp ri cj bi.1.1).1 ne))
  simpa [cap] using card_le_of_injective f inj

end Watson.Delay.Mixed
