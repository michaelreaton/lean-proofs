import Mathlib

namespace Pentagulation.Hand.Word

open scoped Classical

/-- A cyclic word of spokes. Position `t : ℕ` is read modulo `N`; `L t` is the
interior end ("label") of the spoke at that position. `adj` is adjacency of
the interior graph. -/
structure SpokeWord (V : Type) [Fintype V] [DecidableEq V] where
  N : ℕ
  hN : 0 < N
  L : ℕ → V
  periodic : ∀ t, L (t + N) = L t
  interior : Finset V
  adj : V → V → Prop
  adj_symm : ∀ {x y}, adj x y → adj y x
  adj_irrefl : ∀ x, ¬ adj x x
  label_interior : ∀ t, L t ∈ interior
  adj_interior : ∀ {x y}, adj x y → x ∈ interior
  /-- every interior vertex has degree five: spokes plus interior neighbours -/
  degree : ∀ v ∈ interior,
    ((Finset.range N).filter fun t => L t = v).card + (interior.filter (adj v)).card = 5
  /-- Jordan separation: the spokes at positions `a` and `c` together with the
  interior path `L a` (`= L c`) or the edge `L a — L c` separate the positions
  strictly between `a` and `c` from those strictly outside. -/
  sep : ∀ a b c d, a < b → b < c → c < d → d < a + N →
    (L a = L c ∨ adj (L a) (L c)) →
    L b ≠ L a → L b ≠ L c → L d ≠ L a → L d ≠ L c →
    ¬ Relation.ReflTransGen
      (fun x y => x ≠ L a ∧ x ≠ L c ∧ y ≠ L a ∧ y ≠ L c ∧ adj x y) (L b) (L d)

variable {V : Type} [Fintype V] [DecidableEq V] (W : SpokeWord V)

namespace SpokeWord

/-- Three equal consecutive labels; the middle spoke `t + 1` is then alone at
its rim vertex. -/
def Mid (t : ℕ) : Prop := W.L t = W.L (t + 1) ∧ W.L (t + 1) = W.L (t + 2)

/-- Number of mid positions in one period. -/
noncomputable def midCount : ℕ := ((Finset.range W.N).filter fun t => W.Mid t).card

end SpokeWord

export SpokeWord (Mid midCount)

open Finset Relation

namespace SpokeWord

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

end SpokeWord

/-- (A) Ears. If every interior vertex is a label and there are at least two,
two mids carry different labels. -/
theorem two_mids (hall : ∀ v ∈ W.interior, ∃ t, W.L t = v) (h2 : 2 ≤ W.interior.card) :
    ∃ t t', W.Mid t ∧ W.Mid t' ∧ W.L t ≠ W.L t' := by
  have other (a : ℕ) : ∃ p, W.Mid p ∧ W.L p ≠ W.L a := by
    have ex : ∃ v ∈ W.interior, v ≠ W.L a := by
      by_contra! h
      have := card_le_card (show W.interior ⊆ {W.L a} from
        fun v hv => mem_singleton.mpr (h v hv))
      rw [card_singleton] at this
      omega
    obtain ⟨v,hv,ne⟩ := ex
    obtain ⟨t,ht⟩ := hall v hv
    obtain ⟨q,aq,qn,hq⟩ := W.locate a t
    have qa : W.L q ≠ W.L a := by rwa [hq,ht]
    obtain ⟨p,_,_,pa,hp⟩ := W.gap a (a+W.N) q
      (lt_of_le_of_ne aq (by rintro rfl; exact qa rfl)) qn le_rfl (W.periodic a).symm qa
    rcases hp with mid|⟨s,hs,adj⟩
    · exact ⟨p,mid,pa⟩
    obtain ⟨u,hu⟩ := hall s (W.adj_interior (W.adj_symm adj))
    exact (hs u hu).elim
  obtain ⟨t,ht,_⟩ := other 0
  obtain ⟨u,hu,ne⟩ := other t
  exact ⟨u,t,hu,ht,ne⟩

namespace SpokeWord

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

private lemma universal (z : V) (hz : z ∈ W.interior) (hzl : W.Missing z)
    (h6 : W.interior.card = 6) (t : ℕ) : W.adj z (W.L t) := by
  have hd := W.degree z hz
  rw [filter_eq_empty_iff.mpr (fun i _ => hzl i),card_empty,zero_add] at hd
  have eq : W.interior.filter (W.adj z) = W.interior.erase z := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨hv,adj⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨by rintro rfl; exact W.adj_irrefl _ adj,hv⟩
    rw [card_erase_of_mem hz,hd,h6]
  exact (mem_filter.mp (eq.symm ▸ mem_erase.mpr ⟨hzl t,W.label_interior t⟩ :
    W.L t ∈ W.interior.filter (W.adj z))).2

private lemma via (z : V) (hzl : W.Missing z) (all : ∀ t, W.adj z (W.L t))
    {a b c d : ℕ} (ab : a < b) (bc : b < c) (cd : c < d) (dn : d < a + W.N)
    (edge : W.L a = W.L c ∨ W.adj (W.L a) (W.L c))
    (ba : W.L b ≠ W.L a) (bC : W.L b ≠ W.L c)
    (da : W.L d ≠ W.L a) (dc : W.L d ≠ W.L c) : False :=
  W.sep a b c d ab bc cd dn edge ba bC da dc
    (.tail (.single ⟨ba,bC,(hzl a).symm,(hzl c).symm,W.adj_symm (all b)⟩)
      ⟨(hzl a).symm,(hzl c).symm,da,dc,all d⟩)

private noncomputable def mids (v : V) :=
  ((range W.N).filter fun t => W.Mid t ∧ W.L t = v).card

private lemma runBound (z : V) (hzl : W.Missing z) (all : ∀ t, W.adj z (W.L t))
    (v : V) (diff : ∃ a, W.L a ≠ v) : W.cnt v ≤ 2 + W.mids v := by
  by_cases small : W.cnt v ≤ 2
  · omega
  obtain ⟨a,ne⟩ := diff
  obtain ⟨i,l,ai,il,ln,iv,lv,bound⟩ := W.extremes a v (by omega)
  have lt : a < i := lt_of_le_of_ne ai (by rintro rfl; contradiction)
  have run : ∀ u, i ≤ u → u ≤ l → W.L u = v := by
    intro u iu ul
    by_contra un
    have ui : u ≠ i := by rintro rfl; contradiction
    have ul' : u ≠ l := by rintro rfl; contradiction
    exact W.via z hzl all (a := i) (b := u) (c := l) (d := a+W.N)
      (by omega) (by omega) ln (by omega) (.inl (iv.trans lv.symm))
      (by rwa [iv]) (by rwa [lv]) (by rwa [W.periodic,iv]) (by rwa [W.periodic,lv])
  have sub : Ico i (l-1) ⊆ ((Ico a (a+W.N)).filter fun t => W.Mid t ∧ W.L t = v) := by
    intro t ht
    obtain ⟨it,tl⟩ := mem_Ico.mp ht
    have e := run t it (by omega)
    have f := run (t+1) (by omega) (by omega)
    have g := run (t+2) (by omega) (by omega)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,⟨e.trans f.symm,f.trans g.symm⟩,e⟩
  have h := card_le_card sub
  rw [Nat.card_Ico,W.window _ _ a] at h
  · unfold mids; omega
  intro t
  simp only [Mid,show t + W.N + 1 = t + 1 + W.N by omega,
    show t + W.N + 2 = t + 2 + W.N by omega,W.periodic]


private lemma hasMid (v : V) (h : 0 < W.mids v) : ∃ t, W.Mid t ∧ W.L t = v := by
  obtain ⟨t,ht⟩ := card_pos.mp h
  exact ⟨t,(mem_filter.mp ht).2⟩

private lemma leafThree (z : V) (hzl : W.Missing z) (all : ∀ t, W.adj z (W.L t))
    (h6 : W.interior.card = 6) (hmid : ∀ t t', W.Mid t → W.Mid t' → W.L t = W.L t')
    (v : V) (diff : ∃ a, W.L a ≠ v) : W.cnt v ≤ 3 := by
  by_contra! big
  have bound := W.runBound z hzl all v diff
  obtain ⟨t,mt,tv⟩ := W.hasMid v (by omega)
  obtain ⟨a,ha⟩ := diff
  obtain ⟨u,tu,un,ua⟩ := W.locate t a
  have ex : ∃ p, t ≤ p ∧ W.L p ≠ W.L t := ⟨u,tu,by rwa [ua,tv]⟩
  let p := Nat.find ex
  obtain ⟨tp,pt⟩ : t ≤ p ∧ W.L p ≠ W.L t := Nat.find_spec ex
  have pu : p ≤ u := Nat.find_min' ex ⟨tu,by rwa [ua,tv]⟩
  have tp' : t < p := lt_of_le_of_ne tp (fun e => pt (congrArg W.L e.symm))
  have lone : ¬ W.adj (W.L p) (W.L t) := by
    intro adj
    have hd := W.degree _ (W.label_interior t)
    rw [← tv] at big
    unfold cnt at big
    have sub : {W.L p,z} ⊆ W.interior.filter (W.adj (W.L t)) := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_filter]
      exact ⟨⟨W.label_interior p,W.adj_symm adj⟩,W.adj_interior (all t),W.adj_symm (all t)⟩
    have h := card_le_card sub
    rw [card_pair (hzl p)] at h
    omega
  have er : ∃ r, p < r ∧ W.L r ≠ W.L p :=
    ⟨t+W.N,by omega,by rw [W.periodic]; exact pt.symm⟩
  let r := Nat.find er
  obtain ⟨pr,rp⟩ : p < r ∧ W.L r ≠ W.L p := Nat.find_spec er
  have sub : W.interior.filter (W.adj (W.L p)) ⊆ {z,W.L r} := by
    intro w hw
    obtain ⟨hw,adj⟩ := mem_filter.mp hw
    simp only [mem_insert,mem_singleton]
    by_contra! ne
    have occ : ∃ b, W.L b = w := by
      by_contra! miss
      have aw := W.universal w hw miss h6 t
      have dt := W.degree _ (W.label_interior t)
      rw [← tv] at big
      unfold cnt at big
      have lower := card_le_card (show {w,z} ⊆ W.interior.filter (W.adj (W.L t)) by
        simp only [insert_subset_iff,singleton_subset_iff,mem_filter]
        exact ⟨⟨hw,W.adj_symm aw⟩,W.adj_interior (all t),W.adj_symm (all t)⟩)
      rw [card_pair ne.1] at lower
      omega
    obtain ⟨b,hb⟩ := occ
    obtain ⟨d,td,dn,dw⟩ := W.locate t b
    rw [hb] at dw
    clear hb
    subst w
    have dt : W.L d ≠ W.L t := by intro e; rw [e] at adj; contradiction
    have dp : W.L d ≠ W.L p := by intro e; rw [e] at adj; exact W.adj_irrefl _ adj
    have pd : p ≤ d := Nat.find_min' ex ⟨td,dt⟩
    have rd : r ≤ d := Nat.find_min' er ⟨lt_of_le_of_ne pd (by rintro rfl; exact dp rfl),dp⟩
    have dr : d ≠ r := by rintro rfl; exact ne.2 rfl
    exact W.via z hzl all pr (by omega : r < d) dn (by omega) (.inr adj)
      rp ne.2.symm (by rw [W.periodic]; exact pt.symm) (by rw [W.periodic]; exact dt.symm)
  have deg := (card_le_card sub).trans card_le_two
  have hd := W.degree _ (W.label_interior p)
  have bd := W.runBound z hzl all (W.L p) ⟨t,pt.symm⟩
  unfold cnt at bd
  obtain ⟨b,mb,bp⟩ := W.hasMid (W.L p) (by omega)
  exact pt (bp.symm.trans (hmid b t mb mt))

end SpokeWord

/-- (B) Leaf count. Six interior vertices, one of them (`z`) is not a label,
all mids carry one label, at most two mids per period. -/
theorem leaf_word_bound (z : V) (hz : z ∈ W.interior) (hzl : ∀ t, W.L t ≠ z)
    (h6 : W.interior.card = 6)
    (hmid : ∀ t t', W.Mid t → W.Mid t' → W.L t = W.L t')
    (hm : W.midCount ≤ 2) :
    W.N ≤ 10 + W.midCount ∧ W.N ≤ 11 := by
  by_cases const : ∃ v, ∀ t, W.L t = v
  · obtain ⟨v,hv⟩ := const
    have hd := W.degree _ (W.label_interior 0)
    rw [filter_true_of_mem (fun i _ => (hv i).trans (hv 0).symm),card_range] at hd
    omega
  push Not at const
  have all := W.universal z hz hzl h6
  let S := W.interior.erase z
  have size : S.card = 5 := by simp [S,card_erase_of_mem hz,h6]
  have total := W.total S (fun t => mem_erase.mpr ⟨hzl t,W.label_interior t⟩)
  have mids : ∑ v ∈ S, W.mids v = W.midCount := by
    unfold SpokeWord.mids SpokeWord.midCount
    simp_rw [← filter_filter]
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem
      (fun i _ => mem_erase.mpr ⟨hzl i,W.label_interior i⟩)]
  constructor
  · have h := sum_le_sum (s := S) (fun v _ => W.runBound z hzl all v (const v))
    rw [total,sum_add_distrib,mids,sum_const,size] at h
    simpa using h
  have one : ∃ v, ∀ t, W.Mid t → W.L t = v := by
    by_cases e : ∃ u, W.Mid u
    · obtain ⟨u,hu⟩ := e
      exact ⟨_,fun t ht => hmid t u ht hu⟩
    exact ⟨W.L 0,fun t ht => (e ⟨t,ht⟩).elim⟩
  obtain ⟨x,hx⟩ := one
  have bound (v : V) : W.cnt v ≤ 2 + if v = x then 1 else 0 := by
    split
    · exact W.leafThree z hzl all h6 hmid v (const v)
    next ne =>
      have h := W.runBound z hzl all v (const v)
      by_contra! big
      obtain ⟨t,ht,tv⟩ := W.hasMid v (by omega)
      exact ne (tv.symm.trans (hx t ht))
  have h := sum_le_sum (s := S) (fun v _ => bound v)
  rw [total,sum_add_distrib,sum_const,size,sum_ite_eq'] at h
  split at h <;> norm_num at h <;> omega

namespace SpokeWord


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


/-- A frequent label fills a side of size at most six with itself and
the five vertices forced by its own inner gap. -/
private lemma fills (hno : ∀ t, ¬ W.Mid t) {a c : ℕ} (ac : W.L a = W.L c)
    (size : (W.side a c).card ≤ 6) {v : V} (hv : v ∈ W.side a c) (big : 2 < W.cnt v) :
    (W.side a c).card = 6 ∧ ∃ i, a < i ∧ W.L i = v ∧
      ∀ t, a ≤ t → t < i → W.L t ∈ W.side a c → W.L t = v := by
  obtain ⟨i,q,l,ai,iq,ql,ln,iv,lv,qv⟩ := W.spread hno a big
  have ai' := (W.confined ac hv ai (by omega) iv).1
  have lc := (W.confined ac hv (by omega) ln lv).2
  have il := iv.trans lv.symm
  obtain ⟨s,hs,_,six,sub,p,ip,pl,pi,adj⟩ :=
    W.witness hno iq ql (by omega) il (by rwa [iv])
  have earlier (t : ℕ) (at' : a ≤ t) (ti : t < i) : W.L t ∉ W.side i l := by
    rw [← W.periodic t]
    exact W.outside il (by omega) (by omega)
  have pa : W.L p ≠ W.L a := by
    intro e
    exact earlier a le_rfl ai' (e ▸ W.labelSide ip pl pi)
  have outer := W.starSide (by omega : a < p) (by omega : p < c) pa hs adj
  let T := (W.star s).erase (W.L i)
  have ts : T ⊆ (W.side a c).erase v := by
    intro w hw
    obtain ⟨wi,ws⟩ := mem_erase.mp hw
    have wa : w ≠ W.L a := by
      intro e
      subst w
      exact earlier a le_rfl ai' (sub hw)
    exact mem_erase.mpr ⟨by rwa [← iv],outer (mem_erase.mpr ⟨wa,ws⟩)⟩
  have low : 5 ≤ T.card := W.five (x := W.L i) six (Subset.refl _)
  have le := card_le_card ts
  rw [card_erase_of_mem hv] at le
  have eq := eq_of_subset_of_card_le ts (by rw [card_erase_of_mem hv]; omega)
  refine ⟨by omega,i,ai',iv,?_⟩
  intro t at' ti ht
  by_contra ne
  apply earlier t at' ti
  apply sub
  change W.L t ∈ T
  rw [eq]
  exact mem_erase.mpr ⟨ne,ht⟩

private noncomputable def heavy (S : Finset V) := S.filter fun v => 2 < W.cnt v

private lemma sideCount (hno : ∀ t, ¬ W.Mid t) {a c : ℕ} (ac : W.L a = W.L c)
    (low : 5 ≤ (W.side a c).card) (up : (W.side a c).card ≤ 6) :
    (W.heavy (W.side a c)).card + 5 ≤ (W.side a c).card := by
  by_cases empty : W.heavy (W.side a c) = ∅
  · simpa [empty] using low
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨hs,big⟩ := mem_filter.mp hv
  obtain ⟨six,i,ai,iv,first⟩ := W.fills hno ac up hs big
  have sub : W.heavy (W.side a c) ⊆ {v} := by
    intro w hw
    obtain ⟨ws,bw⟩ := mem_filter.mp hw
    obtain ⟨_,j,aj,jw,first'⟩ := W.fills hno ac up ws bw
    apply mem_singleton.mpr
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (first' i ai.le lt (by rwa [iv])).symm.trans iv
    · rw [← jw,← eq,iv]
    exact jw.symm.trans (first j aj.le gt (by rwa [jw]))
  have := card_le_card sub
  rw [card_singleton] at this
  omega

private lemma splitBound (hno : ∀ t, ¬ W.Mid t) (h12 : W.interior.card ≤ 12)
    {x : V} (big : 2 < W.cnt x) :
    W.cnt x ≤ 4 ∧ (W.heavy W.interior).card ≤ 2 ∧
      ∃ s ∈ W.interior, ∃ r ∈ W.interior, s ≠ r ∧ W.Missing s ∧ W.Missing r := by
  have ex : ∃ a, W.L a ≠ x := by
    by_contra! eq
    exact hno 0 ⟨(eq 0).trans (eq 1).symm,(eq 1).trans (eq 2).symm⟩
  obtain ⟨a,ax⟩ := ex
  obtain ⟨i,q,l,ai,iq,ql,ln,ix,lx,qx⟩ := W.spread hno a big
  have ai' : a < i := lt_of_le_of_ne ai (fun e => ax ((congrArg W.L e).trans ix))
  have il := ix.trans lx.symm
  have li := lx.trans (by rw [W.periodic,ix] : x = W.L (i+W.N))
  obtain ⟨s,hs,sm,ss,sub,_⟩ := W.witness hno iq ql (by omega) il (by rwa [ix])
  obtain ⟨r,hr,rm,rs,sub',_⟩ := W.witness hno ln (by omega : a+W.N < i+W.N)
    (by omega) li (by rwa [W.periodic,lx])
  let A := W.side i l
  let B := W.side l (i+W.N)
  have dis : Disjoint A B := W.separate il
  have small : A.card + B.card ≤ 11 := by
    have union : A ∪ B ⊆ W.interior.erase x := by
      intro w hw
      rcases mem_union.mp hw with h|h
      · obtain ⟨hw,ne,_⟩ := mem_filter.mp h
        exact mem_erase.mpr ⟨by rwa [← ix],hw⟩
      obtain ⟨hw,ne,_⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨by rwa [← lx],hw⟩
    have bound := card_le_card union
    rw [card_union_of_disjoint dis,card_erase_of_mem (ix ▸ W.label_interior i)] at bound
    omega
  have lowA : 5 ≤ A.card := W.five ss sub
  have lowB : 5 ≤ B.card := W.five rs sub'
  have xi : x ∈ W.interior := ix ▸ W.label_interior i
  refine ⟨?_,?_,s,(mem_filter.mp sm).1,r,(mem_filter.mp rm).1,?_,hs,hr⟩
  · by_contra! bad
    have hd := W.degree x xi
    change W.cnt x + _ = 5 at hd
    have none (w : V) (hw : w ∈ W.interior) : ¬ W.adj x w := by
      intro adj
      have pos : 0 < (W.interior.filter (W.adj x)).card :=
        card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,adj⟩⟩
      omega
    have noStar (w : V) (hw : w ∈ W.interior) (miss : W.Missing w) : x ∉ W.star w := by
      intro mem
      rcases mem_insert.mp mem with e|h
      · exact miss i (ix.trans e)
      exact none w hw (W.adj_symm (mem_filter.mp h).2)
    rw [ix,erase_eq_of_notMem (noStar s (mem_filter.mp sm).1 hs)] at sub
    rw [lx,erase_eq_of_notMem (noStar r (mem_filter.mp rm).1 hr)] at sub'
    have leA : (W.star s).card ≤ A.card := card_le_card sub
    have leB : (W.star r).card ≤ B.card := card_le_card sub'
    omega
  · have ca : (W.heavy A).card + 5 ≤ A.card := W.sideCount hno il lowA (by change A.card ≤ 6; omega)
    have cb : (W.heavy B).card + 5 ≤ B.card := W.sideCount hno li lowB (by change B.card ≤ 6; omega)
    have cover : W.heavy W.interior ⊆ insert x (W.heavy A ∪ W.heavy B) := by
      intro v hv
      have bv := (mem_filter.mp hv).2
      by_cases vx : v = x
      · exact mem_insert.mpr (.inl vx)
      obtain ⟨t,_,_,it,tu,ul,tn,tv,_⟩ := W.spread hno i bv
      have ti : W.L t ≠ W.L i := by rwa [tv,ix]
      have tl : W.L t ≠ W.L l := by rwa [tv,lx]
      have ne : t ≠ i := fun e => ti (congrArg W.L e)
      apply mem_insert.mpr
      right
      apply mem_union.mpr
      rcases lt_trichotomy t l with lt|eq|gt
      · exact .inl (mem_filter.mpr ⟨tv ▸ W.labelSide (by omega : i < t) lt ti,bv⟩)
      · exact (tl (congrArg W.L eq)).elim
      exact .inr (mem_filter.mpr ⟨tv ▸ W.labelSide gt (by omega : t < i+W.N) tl,bv⟩)
    have le := card_le_card cover
    have ins := card_insert_le x (W.heavy A ∪ W.heavy B)
    have un := card_union_le (W.heavy A) (W.heavy B)
    omega
  · intro eq
    exact disjoint_left.mp dis sm (eq.symm ▸ rm)

end SpokeWord

/-- (C) Chordless count. No mids and at most twelve interior vertices. -/
theorem chordless_word_bound (hno : ∀ t, ¬ W.Mid t) (h12 : W.interior.card ≤ 12) :
    W.N ≤ 24 := by
  by_cases ex : ∃ x, 2 < W.cnt x
  · obtain ⟨x,big⟩ := ex
    obtain ⟨_,few,s,si,r,ri,ne,hs,hr⟩ := W.splitBound hno h12 big
    let S := (W.interior.erase s).erase r
    have size : S.card ≤ 10 := by
      unfold S
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,ri⟩),card_erase_of_mem si]
      omega
    have total := W.total S (fun t => mem_erase.mpr
      ⟨hr t,mem_erase.mpr ⟨hs t,W.label_interior t⟩⟩)
    have bound (v : V) : W.cnt v ≤ 2 + if 2 < W.cnt v then 2 else 0 := by
      split
      next bv => exact (W.splitBound hno h12 bv).1
      next => omega
    have sum := sum_le_sum (s := S) (fun v _ => bound v)
    rw [total,sum_add_distrib,sum_const,← sum_filter,sum_const] at sum
    have sub : W.heavy S ⊆ W.heavy W.interior := by
      intro v hv
      obtain ⟨h,b⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp h).2).2,b⟩
    have le := (card_le_card sub).trans few
    unfold SpokeWord.heavy at le
    simp only [smul_eq_mul] at sum
    omega
  push Not at ex
  have sum := sum_le_sum (s := W.interior) (fun v _ => ex v)
  rw [W.total W.interior W.label_interior,sum_const,smul_eq_mul] at sum
  omega

end Pentagulation.Hand.Word

