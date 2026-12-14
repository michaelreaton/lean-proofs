import Pentagulation.PentagulationSixCoverEnds

/-!
# The cutoff at nineteen and the four remaining end profiles
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk Hand
open scoped Classical
open Finset

def FlatBound (j b p : ℕ) : Prop :=
  (p = 2 → (j = 6 → b ≤ 6) ∧ (j = 8 → b ≤ 11)) ∧
    (2 ≤ p → j = 6 → b ≤ p+4)

def Exceptional (j b p q : ℕ) : Prop :=
  (j = 0 ∧ b = 4 ∧ p = 2 ∧ q = 2) ∨
  (j = 2 ∧ 2 ≤ p ∧ p ≤ 3 ∧ 2 ≤ q ∧ q ≤ 3 ∧ b + 2*p + 2*q = 18)

theorem short_bound {j k w a b m p q n : ℕ} (l : LeafSize a j) (r : LeafSize b k)
    (x : FlatBound j a q) (y : FlatBound k b p) (e : Exceptional w m p q)
    (count : j + k + w ≤ 14) (len : n + 4 ≤ a + b + m) : n ≤ 18 := by
  rcases l with ⟨_,_,_,_,_⟩
  rcases r with ⟨_,_,_,_,_⟩
  unfold FlatBound at x y
  rcases e with ⟨_,_,_,_⟩ | ⟨_,_,_,_,_,_⟩ <;> omega

/-- At eighteen the numerical exclusions admit a two-interior block
between quadrilaterals, with both leaf lengths six. -/
example : LeafSize 6 6 ∧ FlatBound 6 6 2 ∧ Exceptional 2 10 2 2 ∧
    6 + 6 + 2 = 14 ∧ 18 + 4 = 6 + 6 + 10 :=
  ⟨⟨by decide,by decide,by decide,by decide,by decide⟩,by unfold FlatBound; decide,
    by unfold Exceptional; decide,rfl,rfl⟩

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F]
  {K : Disk V D F} {a : K.ChordArc} {c : Cut a} {b : c.R.ChordArc} {f : Cut b}
  {y : f.T.Darts} {n s : ℕ} {d : D} {i j : Bool}

theorem Ends.long (t : Ends c f y) (h : Whole K n s) (hn : 19 ≤ n) :
    ∃ i j, Zig f.R f.right.dart y i j ∧ Long f.R f.right.dart y i j := by
  have := h.count
  have := h.len
  have := c.interiors
  have := f.interiors
  have := c.lengths.1
  have := f.lengths.1
  rcases t.strip with ⟨p,q,r,e⟩ | ⟨i,j,z⟩
  · obtain ⟨u,v⟩ := t.gain h r.apart
    simp only [r.left] at v
    simp only [r.right] at u
    have := short_bound (n := n) t.first.size t.second.size (t.first.with_level q u)
      (t.second.with_level p v) e (by omega) (by omega)
    omega
  · rcases z.info with ⟨tri,_⟩ | l
    · have := t.first.size.sum t.second.size (by omega)
      have := tri.len
      omega
    · exact ⟨_,_,z,l⟩

def Row (K : Disk V D F) (d : D) (i : Bool) :=
  Rows K.interiorVertices.card K.surplus (valence K d i) (valence K d (!i)) (extra K d)

structure Profile (K : Disk V D F) (d : D) (i : Bool) : Prop where
  leaf : Leaf K d
  row : Row K d i
  six : K.interiorVertices.card = 6 → K.boundaryLength ≤ 6
  seven : K.interiorVertices.card = 7 → K.boundaryLength ≤ 8

omit [DecidableEq D] in
theorem Leaf.charge (l : Leaf K d) (i : Bool) :
    K.interiorVertices.card + 2 = 2*K.surplus + valence K d i +
      valence K d (!i) + extra K d := by
  cases i
  · exact l.marked.charge
  · change _ = 2*K.surplus + K.degree (K.tail (K.reverse d)) + K.degree (K.tail d) + _
    have := l.marked.charge
    omega

theorem Leaf.profile (l : Leaf K d) (r : Row K d i) : Profile K d i := by
  obtain ⟨h₆,h₇,-⟩ := l.marked.leaf_sizes l.ch l.small
  unfold Row Rows at r
  refine ⟨l,r,fun h => (h₆ h).2 ?_,fun h => (h₇ h).2 ?_⟩ <;>
    cases i <;> simp only [valence,tip,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,↓reduceIte] at r <;> omega

omit [DecidableEq D] in
theorem Leaf.min (l : Leaf K d) (i : Bool) : 2 ≤ valence K d i :=
  l.marked.min (tip_outer (K := K) (d := d) (l.marked.rim _ (by simp)) i)

theorem Ends.profiles (t : Ends c f y) (h : Whole K n s)
    (z : Zig f.R f.right.dart y i j) (l : Long f.R f.right.dart y i j) :
    Profile c.L c.left.dart j ∧ Profile f.L f.left.dart i := by
  obtain ⟨u,v⟩ := t.gain h l.apart
  specialize u j
  specialize v i
  rw [l.right.2] at u
  rw [l.left.2] at v
  have := h.count
  have := h.charge
  have := c.interiors
  have := f.interiors
  have := c.surplus h.marked
  have := f.surplus t.side
  have := z.surplus t.middle
  have := l.empty
  obtain ⟨r,r'⟩ := four_rows t.first.size.lo (by omega) (t.first.min (!j)) (t.first.charge j)
    t.second.size.lo (by omega) (t.second.min (!i)) (t.second.charge i) (by omega)
  exact ⟨t.first.profile r,t.second.profile r'⟩

theorem Whole.profiles (h : Whole K n s) (hn : 19 ≤ n) :
    ∃ (a : K.ChordArc) (c : Cut a) (b : c.R.ChordArc) (f : Cut b)
      (y : f.T.Darts) (i j : Bool), Ends c f y ∧ Zig f.R f.right.dart y i j ∧
      Long f.R f.right.dart y i j ∧ Profile c.L c.left.dart j ∧ Profile f.L f.left.dart i := by
  obtain ⟨a,c,b,f,y,t⟩ := h.expose hn
  obtain ⟨i,j,z,l⟩ := t.long h hn
  exact ⟨a,c,b,f,y,i,j,t,z,l,t.profiles h z l⟩

/-- The two marked end disks, both actual cuts and the alternating strip
between them, for every opened minimum map in the stable range. -/
theorem opened_profiles (A : PentMap n (n + 14)) (hn : 19 ≤ n) :
    ∃ (a : (opened A hn).ChordArc) (c : Cut a) (b : c.R.ChordArc) (f : Cut b)
      (y : f.T.Darts) (i j : Bool), Ends c f y ∧ Zig f.R f.right.dart y i j ∧
      Long f.R f.right.dart y i j ∧ Profile c.L c.left.dart j ∧ Profile f.L f.left.dart i := by
  exact (opened_whole A hn).profiles hn

end Pentagulation.Six.Cover
