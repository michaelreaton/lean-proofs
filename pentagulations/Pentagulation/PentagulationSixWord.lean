import Pentagulation.PentagulationHandWord

/-!
# The chordless spoke-word bound at fourteen interior vertices

`Hand.Word.chordless_word_bound` gives `N ≤ 24` spokes for a chordless word
without mids and with at most twelve interior vertices. A minimum
pentagulation has fourteen interior vertices minus its skips, so the bound is
needed at fourteen. This file proves `N ≤ 36` there
(`chordless_word_bound_fourteen`), by a relaxed argument: inside a gap of a split letter take a
shortest gap; its letters are confined and run once, so they occur at most
twice; the missing vertex found by the gap lemma and four of its neighbours
give five vertices of that side with at most eight occurrences in all.

The helpers from `cnt` to `five` are private in `PentagulationHandWord`; they
are copied here verbatim (and kept private) so that the existing file is not
edited.
-/

namespace Pentagulation.Hand.Word

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (W : SpokeWord V)

open Finset Relation

namespace SpokeWord

/-! ### Copied from `PentagulationHandWord` (private there) -/

private noncomputable def cnt (v : V) := ((range W.N).filter fun t => W.L t = v).card

private lemma window (P : ℕ → Prop) [DecidablePred P] (hp : ∀ t, P (t + W.N) ↔ P t)
    (a : ℕ) : ((Ico a (a + W.N)).filter P).card = ((range W.N).filter P).card := by
  let f := fun t => if P t then 1 else 0
  rw [card_filter, card_filter]
  change ∑ i ∈ Ico a (a + W.N), f i = ∑ i ∈ range W.N, f i
  apply Nat.add_left_cancel (n := ∑ i ∈ range a, f i)
  rw [sum_range_add_sum_Ico f (show a ≤ a + W.N by omega), Nat.add_comm a W.N, sum_range_add, add_comm]
  simp only [f, Nat.add_comm W.N, hp]

private lemma countAt (v : V) (a : ℕ) :
    ((Ico a (a + W.N)).filter fun t => W.L t = v).card = W.cnt v :=
  W.window _ (by intro t; rw [W.periodic]) a

private lemma locate (a t : ℕ) : ∃ u, a ≤ u ∧ u < a + W.N ∧ W.L u = W.L t := by
  have hp : Function.Periodic W.L W.N := W.periodic
  have h : 0 < W.cnt (W.L t) := card_pos.mpr
    ⟨t % W.N, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ W.hN), hp.map_mod_nat t⟩⟩
  rw [← W.countAt _ a] at h
  obtain ⟨u, hu⟩ := card_pos.mp h
  simp only [mem_filter, mem_Ico] at hu
  exact ⟨u, hu.1.1, hu.1.2, hu.2⟩

private def Cut (i l : ℕ) : Prop :=
  (W.L i = W.L l ∨ W.adj (W.L i) (W.L l)) ∧
  ∃ q, i < q ∧ q < l ∧ W.L q ≠ W.L i ∧ W.L q ≠ W.L l

private def Missing (s : V) := ∀ t, W.L t ≠ s

/-- A shortest crosscut with a third label leaves room for only two
distinct labelled neighbours of the first new label. -/
private lemma ear (a b : ℕ) (h : W.Cut a b) (_len : b ≤ a + W.N) :
    ∃ p, a < p ∧ p < b ∧ (W.Mid p ∨ ∃ s, W.Missing s ∧ W.adj (W.L p) s) := by
  have ex : ∃ n, ∃ i l, a ≤ i ∧ l ≤ b ∧ W.Cut i l ∧ l - i = n :=
    ⟨_, a, b, le_rfl, le_rfl, h, rfl⟩
  obtain ⟨i,l,ai,lb,⟨edge,q,iq,ql,qi,ql'⟩,span⟩ := Nat.find_spec ex
  have short : ∀ u v, i ≤ u → v ≤ l → v - u < l - i → ¬ W.Cut u v := by
    intro u v iu vl lt cut
    exact Nat.find_min ex (by omega : v - u < Nat.find ex)
      ⟨u,v,by omega,by omega,cut,rfl⟩
  have ep : ∃ p, i < p ∧ W.L p ≠ W.L i := ⟨q,iq,qi⟩
  let p := Nat.find ep
  obtain ⟨ip,pi⟩ : i < p ∧ W.L p ≠ W.L i := Nat.find_spec ep
  have pq : p ≤ q := Nat.find_min' ep ⟨iq,qi⟩
  have pl : W.L p ≠ W.L l := by
    intro e
    have ne : p ≠ q := by rintro rfl; exact ql' e
    exact short p l (by omega) le_rfl (by omega)
      ⟨.inl e,q,by omega,ql,by rwa [e],ql'⟩
  refine ⟨p,by omega,by omega,?_⟩
  by_cases hm : W.Mid p
  · exact .inl hm
  right
  by_contra bad
  have inside : ∀ w, w ≠ W.L i → w ≠ W.L l →
      (W.L p = w ∨ W.adj (W.L p) w) →
      ∀ d, i ≤ d → d < i + W.N → W.L d = w → d < l := by
    intro w wi wl link d id' dn dw
    subst w
    by_contra! ld
    have dl : l < d := lt_of_le_of_ne ld (by intro e; subst d; exact wl rfl)
    apply W.sep i p l d ip (by omega) dl dn edge pi pl wi wl
    rcases link with e|e
    · rw [e]
    · exact .single ⟨pi,pl,wi,wl,e⟩
  have er : ∃ r, p < r ∧ W.L r ≠ W.L p := ⟨l,by omega,Ne.symm pl⟩
  let r := Nat.find er
  obtain ⟨pr,rp⟩ : p < r ∧ W.L r ≠ W.L p := Nat.find_spec er
  have early : ∀ d, i ≤ d → W.L d ≠ W.L i → p ≤ d := by
    intro d hd ne
    exact Nat.find_min' ep ⟨lt_of_le_of_ne hd (by rintro rfl; exact ne rfl),ne⟩
  have deg : (W.interior.filter (W.adj (W.L p))).card ≤ 2 := by
    apply le_trans _ (card_le_two (a := W.L i) (b := W.L r))
    apply card_le_card
    intro w hw
    have adj := (mem_filter.mp hw).2
    simp only [mem_insert,mem_singleton]
    by_cases wi : w = W.L i
    · exact .inl wi
    right
    by_contra wr
    have ew : ∃ d, i ≤ d ∧ d ≤ l ∧ W.L d = w := by
      by_cases wl : w = W.L l
      · exact ⟨l,by omega,le_rfl,wl.symm⟩
      have occ : ∃ t, W.L t = w := by
        by_contra! ho
        exact bad ⟨w,ho,adj⟩
      obtain ⟨t,ht⟩ := occ
      obtain ⟨d,id',dn,dw⟩ := W.locate i t
      rw [ht] at dw
      exact ⟨d,id',(inside w wi wl (.inr adj) d id' dn dw).le,dw⟩
    obtain ⟨d,id',dl,dw⟩ := ew
    subst w
    have pd := early d id' wi
    have dp : W.L d ≠ W.L p := by intro e; rw [e] at adj; exact W.adj_irrefl _ adj
    have rd : r ≤ d := Nat.find_min' er ⟨lt_of_le_of_ne pd (by rintro rfl; exact dp rfl),dp⟩
    have ne : d ≠ r := by rintro rfl; exact wr rfl
    exact short p d (by omega) dl (by omega) ⟨.inr adj,r,pr,by omega,rp,Ne.symm wr⟩
  have few : W.cnt (W.L p) ≤ 2 := by
    rw [← W.countAt _ i]
    apply le_trans _ (card_le_two (a := p) (b := p+1))
    apply card_le_card
    intro d hd
    obtain ⟨⟨id',dn⟩,dp⟩ := (show (i ≤ d ∧ d < i + W.N) ∧ W.L d = W.L p by
      simpa only [mem_filter,mem_Ico] using hd)
    have dl := inside _ pi pl (.inl rfl) d id' dn dp
    have pd := early d id' (by rwa [dp])
    simp only [mem_insert,mem_singleton]
    by_contra! ne
    have eq : ∀ u, p < u → u < d → W.L u = W.L p := by
      intro u pu ud
      by_contra hu
      exact short p d (by omega) dl.le (by omega)
        ⟨.inl dp.symm,u,pu,ud,hu,by rwa [dp]⟩
    have e := eq (p+1) (by omega) (by omega)
    exact hm ⟨e.symm,e.trans (if h' : p+2 = d then by rw [h',dp] else
      (eq (p+2) (by omega) (by omega)).symm)⟩
  have hd := W.degree _ (W.label_interior p)
  unfold cnt at few
  omega


private lemma gap (a b q : ℕ) (aq : a < q) (qb : q < b) (len : b ≤ a + W.N)
    (ab : W.L a = W.L b) (qa : W.L q ≠ W.L a) :
    ∃ p, a < p ∧ p < b ∧ W.L p ≠ W.L a ∧
      (W.Mid p ∨ ∃ s, W.Missing s ∧ W.adj (W.L p) s) := by
  obtain ⟨i,hi,imax⟩ := exists_max_image ((Ico a q).filter fun t => W.L t = W.L a) id
    ⟨a,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,aq⟩,rfl⟩⟩
  obtain ⟨l,hl,lmin⟩ := exists_min_image ((Ioc q b).filter fun t => W.L t = W.L a) id
    ⟨b,mem_filter.mpr ⟨mem_Ioc.mpr ⟨qb,le_rfl⟩,ab.symm⟩⟩
  simp only [mem_filter,mem_Ico,mem_Ioc,id] at hi hl imax lmin
  obtain ⟨p,ip,pl,hp⟩ := W.ear i l
    ⟨.inl (hi.2.trans hl.2.symm),q,hi.1.2,hl.1.1,by rwa [hi.2],by rwa [hl.2]⟩ (by omega)
  refine ⟨p,by omega,by omega,?_,hp⟩
  intro e
  rcases lt_trichotomy p q with lt|eq|gt
  · exact (imax p ⟨⟨by omega,lt⟩,e⟩).not_gt ip
  · exact qa (eq ▸ e)
  · exact (lmin p ⟨⟨gt,by omega⟩,e⟩).not_gt pl


private lemma total (S : Finset V) (hs : ∀ t, W.L t ∈ S) :
    ∑ v ∈ S, W.cnt v = W.N := by
  unfold cnt
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun i _ => hs i),card_range]

private lemma extremes (a : ℕ) (v : V) (pos : 0 < W.cnt v) :
    ∃ i l, a ≤ i ∧ i ≤ l ∧ l < a + W.N ∧ W.L i = v ∧ W.L l = v ∧
      W.cnt v ≤ l + 1 - i := by
  let S := (Ico a (a+W.N)).filter fun t => W.L t = v
  have eq : S.card = W.cnt v := W.countAt v a
  have hn : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi,lo⟩ := exists_min_image S id hn
  obtain ⟨l,hl,up⟩ := exists_max_image S id hn
  have bound := card_le_card (show S ⊆ Ico i (l+1) from
    fun t ht => mem_Ico.mpr ⟨lo t ht,Nat.lt_succ_of_le (up t ht)⟩)
  rw [Nat.card_Ico,eq] at bound
  exact ⟨i,l,(mem_Ico.mp (mem_filter.mp hi).1).1,lo l hl,
    (mem_Ico.mp (mem_filter.mp hl).1).2,(mem_filter.mp hi).2,(mem_filter.mp hl).2,bound⟩


private def Path (x : V) := ReflTransGen
  (fun v w => v ≠ x ∧ v ≠ x ∧ w ≠ x ∧ w ≠ x ∧ W.adj v w)

private lemma reverse {x v w : V} (p : W.Path x v w) : W.Path x w v := by
  unfold Path at *
  induction p with
  | refl => exact .refl
  | tail _ e ih =>
    exact ReflTransGen.head ⟨e.2.2.1,e.2.2.1,e.1,e.1,W.adj_symm e.2.2.2.2⟩ ih

private noncomputable def side (a c : ℕ) := W.interior.filter fun v =>
  v ≠ W.L a ∧ ∃ p, a < p ∧ p < c ∧ W.L p ≠ W.L a ∧ W.Path (W.L a) (W.L p) v

private lemma labelSide {a c p : ℕ} (ap : a < p) (pc : p < c) (ne : W.L p ≠ W.L a) :
    W.L p ∈ W.side a c :=
  mem_filter.mpr ⟨W.label_interior p,ne,p,ap,pc,ne,ReflTransGen.refl⟩

private lemma outside {a c d : ℕ} (ac : W.L a = W.L c) (cd : c < d) (dn : d < a+W.N) :
    W.L d ∉ W.side a c := by
  intro h
  obtain ⟨_,da,p,ap,pc,pa,path⟩ := mem_filter.mp h
  have no := W.sep a p c d ap pc cd dn (.inl ac) pa (by rwa [← ac]) da (by rwa [← ac])
  rw [← ac] at no
  exact no path

private lemma separate {a c : ℕ} (ac : W.L a = W.L c) :
    Disjoint (W.side a c) (W.side c (a+W.N)) := by
  apply disjoint_left.mpr
  intro v hv hv'
  obtain ⟨_,_,p,ap,pc,pa,path⟩ := mem_filter.mp hv
  obtain ⟨_,_,d,cd,dn,dc,path'⟩ := mem_filter.mp hv'
  have no := W.sep a p c d ap pc cd dn (.inl ac) pa (by rwa [← ac]) (by rwa [ac]) dc
  rw [← ac] at no path'
  exact no (ReflTransGen.trans path (W.reverse path'))

private noncomputable def star (s : V) := insert s (W.interior.filter (W.adj s))

private lemma starSize {s : V} (hs : W.Missing s) (hi : s ∈ W.interior) :
    (W.star s).card = 6 := by
  have hd := W.degree s hi
  rw [filter_eq_empty_iff.mpr (fun i _ => hs i),card_empty,zero_add] at hd
  unfold star
  rw [card_insert_of_notMem (by simp [W.adj_irrefl]),hd]

private lemma starSide {a c p : ℕ} {s : V} (ap : a < p) (pc : p < c)
    (pa : W.L p ≠ W.L a) (hs : W.Missing s) (adj : W.adj (W.L p) s) :
    (W.star s).erase (W.L a) ⊆ W.side a c := by
  intro v hv
  obtain ⟨va,hv⟩ := mem_erase.mp hv
  have sa := (hs a).symm
  have path : W.Path (W.L a) (W.L p) s := ReflTransGen.single ⟨pa,pa,sa,sa,adj⟩
  rcases mem_insert.mp hv with e|h
  · subst v
    exact mem_filter.mpr ⟨W.adj_interior (W.adj_symm adj),sa,p,ap,pc,pa,path⟩
  obtain ⟨vi,sv⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨vi,va,p,ap,pc,pa,ReflTransGen.tail path ⟨sa,sa,va,va,sv⟩⟩

private lemma witness (hno : ∀ t, ¬ W.Mid t) {a c q : ℕ} (aq : a < q) (qc : q < c)
    (len : c ≤ a+W.N) (ac : W.L a = W.L c) (qa : W.L q ≠ W.L a) :
    ∃ s, W.Missing s ∧ s ∈ W.side a c ∧ (W.star s).card = 6 ∧
      (W.star s).erase (W.L a) ⊆ W.side a c ∧
      ∃ p, a < p ∧ p < c ∧ W.L p ≠ W.L a ∧ W.adj (W.L p) s := by
  obtain ⟨p,ap,pc,pa,mid|⟨s,hs,adj⟩⟩ := W.gap a c q aq qc len ac qa
  · exact (hno p mid).elim
  have sub := W.starSide ap pc pa hs adj
  exact ⟨s,hs,sub (mem_erase.mpr ⟨(hs a).symm,mem_insert_self _ _⟩),
    W.starSize hs (W.adj_interior (W.adj_symm adj)),sub,p,ap,pc,pa,adj⟩

private lemma spread (hno : ∀ t, ¬ W.Mid t) (a : ℕ) {v : V} (big : 2 < W.cnt v) :
    ∃ i q l, a ≤ i ∧ i < q ∧ q < l ∧ l < a+W.N ∧ W.L i = v ∧ W.L l = v ∧ W.L q ≠ v := by
  obtain ⟨i,l,ai,il,ln,iv,lv,bd⟩ := W.extremes a v (by omega)
  have ex : ∃ q, i < q ∧ q < l ∧ W.L q ≠ v := by
    by_contra! h
    have e : W.L (i+1) = v := h _ (by omega) (by omega)
    have f : W.L (i+2) = v := by
      rcases (show i+2 ≤ l by omega).eq_or_lt with eq|lt
      · rwa [eq]
      exact h _ (by omega) lt
    exact hno i ⟨iv.trans e.symm,e.trans f.symm⟩
  obtain ⟨q,iq,ql,qv⟩ := ex
  exact ⟨i,q,l,ai,iq,ql,ln,iv,lv,qv⟩


private lemma confined {a c : ℕ} (ac : W.L a = W.L c)
    {v : V} (hv : v ∈ W.side a c) {t : ℕ} (at' : a ≤ t) (tn : t < a+W.N)
    (tv : W.L t = v) : a < t ∧ t < c := by
  subst v
  have ta := (mem_filter.mp hv).2.1
  have tc : W.L t ≠ W.L c := by rwa [← ac]
  have ne : t ≠ a := fun e => ta (congrArg W.L e)
  have ne' : t ≠ c := fun e => tc (congrArg W.L e)
  exact ⟨by omega,by by_contra! h; exact W.outside ac (by omega : c < t) tn hv⟩

private lemma five {s x : V} {S : Finset V} (six : (W.star s).card = 6)
    (sub : (W.star s).erase x ⊆ S) : 5 ≤ S.card := by
  have inc : W.star s ⊆ insert x S := by
    intro w hw
    by_cases e : w = x
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (sub (mem_erase.mpr ⟨e,hw⟩)))
  have := card_le_card inc
  have := card_insert_le x S
  omega



/-! ### New: cheap sides -/

private lemma cnt_le_two_of_short (hno : ∀ t, ¬ W.Mid t) {lo hi i l : ℕ}
    (il : W.L i = W.L l) (_len : l ≤ i + W.N) (loi : lo ≤ i) (lhi : l ≤ hi)
    (short : ∀ u v, lo ≤ u → v ≤ hi → v - u < l - i →
      ¬ (W.L u = W.L v ∧ ∃ r, u < r ∧ r < v ∧ W.L r ≠ W.L u))
    {v : V} (hv : v ∈ W.side i l) : W.cnt v ≤ 2 := by
  by_contra! big
  obtain ⟨u₁, u₃, iu, u13, un, h1, h3, bound⟩ := W.extremes i v (by omega)
  have c1 := W.confined il hv iu (by omega) h1
  have c3 := W.confined il hv (by omega) un h3
  have all : ∀ r, u₁ < r → r < u₃ → W.L r = v := by
    intro r ur ru
    by_contra hr
    exact short u₁ u₃ (by omega) (by omega) (by omega) ⟨h1.trans h3.symm, r, ur, ru, by rwa [h1]⟩
  have e1 : W.L (u₁ + 1) = v := all _ (by omega) (by omega)
  have e2 : W.L (u₁ + 2) = v := by
    rcases (show u₁ + 2 ≤ u₃ by omega).eq_or_lt with eq | lt
    · rw [eq, h3]
    · exact all _ (by omega) lt
  exact hno u₁ ⟨h1.trans e1.symm, e1.trans e2.symm⟩

private lemma missing_cnt {s : V} (hs : W.Missing s) : W.cnt s = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun t _ => hs t

/-- Five vertices of a side with at most eight occurrences in all. -/
private lemma cheap (hno : ∀ t, ¬ W.Mid t) {a c q : ℕ} (aq : a < q) (qc : q < c)
    (len : c ≤ a + W.N) (ac : W.L a = W.L c) (qa : W.L q ≠ W.L a) :
    ∃ T ⊆ W.side a c, T.card = 5 ∧ ∑ v ∈ T, W.cnt v ≤ 8 := by
  -- the consecutive occurrences of `L a` around `q`
  obtain ⟨a', ha', amax⟩ := exists_max_image ((Ico a q).filter fun t => W.L t = W.L a) id
    ⟨a, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, aq⟩, rfl⟩⟩
  obtain ⟨c', hc', cmin⟩ := exists_min_image ((Ioc q c).filter fun t => W.L t = W.L a) id
    ⟨c, mem_filter.mpr ⟨mem_Ioc.mpr ⟨qc, le_rfl⟩, ac.symm⟩⟩
  simp only [mem_filter, mem_Ico, mem_Ioc, id] at ha' hc' amax cmin
  have free : ∀ t, a' < t → t < c' → W.L t ≠ W.L a := by
    intro t at' tc e
    rcases lt_trichotomy t q with lt | eq | gt
    · exact (amax t ⟨⟨by omega, lt⟩, e⟩).not_gt at'
    · exact qa (eq ▸ e)
    · exact (cmin t ⟨⟨gt, by omega⟩, e⟩).not_gt tc
  -- a shortest gap inside
  have ex : ∃ m, ∃ i l, a' ≤ i ∧ l ≤ c' ∧ W.L i = W.L l ∧
      (∃ r, i < r ∧ r < l ∧ W.L r ≠ W.L i) ∧ l - i = m :=
    ⟨_, a', c', le_rfl, le_rfl, ha'.2.trans hc'.2.symm,
      ⟨q, ha'.1.2, hc'.1.1, by rwa [ha'.2]⟩, rfl⟩
  obtain ⟨i, l, ai, lc, il, ⟨r, ir, rl, ri⟩, span⟩ := Nat.find_spec ex
  have short : ∀ u v, a' ≤ u → v ≤ c' → v - u < l - i →
      ¬ (W.L u = W.L v ∧ ∃ r, u < r ∧ r < v ∧ W.L r ≠ W.L u) := by
    intro u v au vc lt ⟨e, h⟩
    exact Nat.find_min ex (by omega : v - u < Nat.find ex) ⟨u, v, au, vc, e, h, rfl⟩
  have hlen : l ≤ i + W.N := by omega
  obtain ⟨p, ip, pl, pi, hp⟩ := W.gap i l r ir rl hlen il (by exact ri)
  obtain ⟨s, hs, adj⟩ := hp.resolve_left (hno p)
  have sub := W.starSide ip pl pi hs adj
  have six := W.starSize hs (W.adj_interior (W.adj_symm adj))
  let T₀ := (W.star s).erase (W.L i)
  have hT₀ : 5 ≤ T₀.card := by
    have := card_le_card (show W.star s ⊆ insert (W.L i) T₀ from fun w hw => by
      by_cases e : w = W.L i
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨e, hw⟩)))
    have := card_insert_le (W.L i) T₀
    omega
  have sT : s ∈ T₀ := mem_erase.mpr ⟨(hs i).symm, mem_insert_self _ _⟩
  -- the letter of the outer gap is not in `T₀`
  have xT : W.L a ∉ T₀ := by
    intro hx
    by_cases e : W.L i = W.L a
    · exact (mem_erase.mp hx).1 e.symm
    have hside : W.L a ∈ W.side i l := sub hx
    have hc'x : W.L c' = W.L a := hc'.2
    have ic : i ≤ c' := by omega
    by_cases cn : c' < i + W.N
    · have := W.confined il hside ic cn hc'x
      omega
    · have : i = a := by omega
      exact e (by rw [this])
  -- every vertex of `T₀` lies in the outer side and occurs at most twice
  have pa : W.L p ≠ W.L a := free p (by omega) (by omega)
  have inOuter : T₀ ⊆ W.side a c := by
    intro v hv
    have va : v ≠ W.L a := fun e => xT (e ▸ hv)
    have sa : s ≠ W.L a := (hs a).symm
    have path : W.Path (W.L a) (W.L p) s := ReflTransGen.single ⟨pa, pa, sa, sa, adj⟩
    have hvi : v ∈ W.interior := (mem_filter.mp (sub hv)).1
    refine mem_filter.mpr ⟨hvi, va, p, by omega, by omega, pa, ?_⟩
    rcases mem_insert.mp (mem_erase.mp hv).2 with e | h
    · rw [e]; exact path
    · exact ReflTransGen.tail path ⟨sa, sa, va, va, (mem_filter.mp h).2⟩
  have twice : ∀ v ∈ T₀, W.cnt v ≤ 2 := fun v hv =>
    W.cnt_le_two_of_short hno il hlen ai lc short (sub hv)
  -- choose five, the missing vertex among them
  obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq (s := T₀.erase s) (n := 4)
    (by rw [card_erase_of_mem sT]; omega)
  have sU : s ∉ U := fun h => (mem_erase.mp (hU h)).1 rfl
  refine ⟨insert s U, ?_, by rw [card_insert_of_notMem sU, hUc], ?_⟩
  · intro v hv
    rcases mem_insert.mp hv with e | h
    · exact inOuter (e ▸ sT)
    · exact inOuter (mem_erase.mp (hU h)).2
  · rw [sum_insert sU, W.missing_cnt hs, zero_add]
    calc ∑ v ∈ U, W.cnt v ≤ ∑ _v ∈ U, 2 :=
          sum_le_sum fun v hv => twice v (mem_erase.mp (hU hv)).2
      _ = 8 := by rw [sum_const, hUc]; rfl

private lemma cnt_le_five {v : V} (hv : v ∈ W.interior) : W.cnt v ≤ 5 := by
  have := W.degree v hv
  unfold cnt
  omega

end SpokeWord

/-- **Chordless count at fourteen.** No mids and at most fourteen interior
vertices give at most thirty-six spokes. -/
theorem chordless_word_bound_fourteen (hno : ∀ t, ¬ W.Mid t)
    (h14 : W.interior.card ≤ 14) : W.N ≤ 36 := by
  by_cases ex : ∃ x, 2 < W.cnt x
  · obtain ⟨x, big⟩ := ex
    have ex' : ∃ a, W.L a ≠ x := by
      by_contra! eq
      exact hno 0 ⟨(eq 0).trans (eq 1).symm, (eq 1).trans (eq 2).symm⟩
    obtain ⟨a, ax⟩ := ex'
    obtain ⟨i, q, l, ai, iq, ql, ln, ix, lx, qx⟩ := W.spread hno a big
    have ai' : a < i := lt_of_le_of_ne ai (fun e => ax ((congrArg W.L e).trans ix))
    have il := ix.trans lx.symm
    have li : W.L l = W.L (i + W.N) := lx.trans (by rw [W.periodic, ix])
    obtain ⟨A, hA, hAc, hAs⟩ := W.cheap hno iq ql (by omega) il (by rwa [ix])
    obtain ⟨B, hB, hBc, hBs⟩ := W.cheap hno (by omega : l < a + W.N)
      (by omega : a + W.N < i + W.N) (by omega) li (by rwa [W.periodic, lx])
    have dis : Disjoint A B :=
      disjoint_of_subset_left hA (disjoint_of_subset_right hB (W.separate il))
    have sub : A ∪ B ⊆ W.interior := by
      intro v hv
      rcases mem_union.mp hv with h | h
      · exact (mem_filter.mp (hA h)).1
      · exact (mem_filter.mp (hB h)).1
    have total := W.total W.interior W.label_interior
    rw [← sum_sdiff sub, sum_union dis] at total
    have rest : ∑ v ∈ W.interior \ (A ∪ B), W.cnt v ≤ 5 * (W.interior \ (A ∪ B)).card := by
      calc _ ≤ ∑ _v ∈ W.interior \ (A ∪ B), 5 :=
            sum_le_sum fun v hv => W.cnt_le_five (mem_sdiff.mp hv).1
        _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    have card := card_sdiff_of_subset sub
    rw [card_union_of_disjoint dis, hAc, hBc] at card
    omega
  · push Not at ex
    have sum := sum_le_sum (s := W.interior) (fun v _ => ex v)
    rw [W.total W.interior W.label_interior, sum_const, smul_eq_mul] at sum
    omega

end Pentagulation.Hand.Word
