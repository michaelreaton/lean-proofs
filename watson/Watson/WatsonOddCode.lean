import Watson.WatsonOptimal
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic

/-!
# Odd lengths on four letters

At odd length k the Hadamard row sums are negative, so equality in
the norm bound is impossible. A largest even-distance code becomes
a subgroup after translation, hence its size is a power of two.
-/
namespace Watson.Cover
open Fintype
open scoped Classical
variable {k : ℕ}

private lemma strict (hk : Odd k) (S : Finset (Fin k → Fin 4))
    (he : ∀ x ∈ S, ∀ y ∈ S, kernel x y = 1) : S.card < 2^k := by
  apply lt_of_le_of_ne (even_bound S he)
  intro hs
  let F (z : Fin k → Fin 4) := ∑ x ∈ S, kernel x z
  have onS (z) (hz : z ∈ S) : F z = (S.card : ℤ) := by
    unfold F
    rw [Finset.sum_congr (s₂ := S) (g := fun _ => (1 : ℤ)) rfl (fun x hx => he x hx z hz)]
    simp
  have off : ∑ z ∈ Sᶜ, (F z)^2 = 0 := by
    have h := Finset.sum_add_sum_compl S (fun z => (F z)^2)
    have ht : ∑ z ∈ S, (F z)^2 = (S.card : ℤ) * 4^k := by
      rw [Finset.sum_congr (s₂ := S) (g := fun _ => (S.card : ℤ)^2) rfl
        (fun z hz => congrArg (fun a : ℤ => a^2) (onS z hz))]
      have hp : ((S.card : ℤ))^2 = 4^k := by
        rw [hs]
        push_cast
        rw [← pow_mul,mul_comm,pow_mul]
        norm_num
      rw [hp]
      simp
    rw [ht,show (∑ z, (F z)^2) = _ from energy S] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hf : ∑ z ∈ Sᶜ, F z = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg (F z))).mp off z hz
    exact sq_eq_zero_iff.mp h
  have row (x : Fin k → Fin 4) : ∑ z, kernel x z = -(2:ℤ)^k := by
    unfold kernel
    rw [← Fintype.prod_sum (κ := fun _ : Fin k => Fin 4) (fun i z => sign (x i) z)]
    have h4 : ∀ a : Fin 4, ∑ z, sign a z = -2 := by decide +kernel
    simp only [h4,Finset.prod_const,Finset.card_univ,card_fin,hk.neg_pow]
  have total : ∑ z, F z = (S.card : ℤ) * (-(2:ℤ)^k) := by
    unfold F
    rw [Finset.sum_comm]
    simp [row]
  have h := Finset.sum_add_sum_compl S F
  rw [hf,total,Finset.sum_congr (s₂ := S) (g := fun _ => (S.card : ℤ)) rfl onS] at h
  simp [hs] at h
  have hp : (0:ℤ) < 2^k := by positivity
  nlinarith

private abbrev K := Fin 2 × Fin 2
private def letter : K ≃ Fin 4 := finProdFinEquiv
private def mapWord (k : ℕ) : (Fin k → K) ≃ (Fin k → Fin 4) :=
  Equiv.arrowCongr (Equiv.refl _) letter

private lemma polar : ∀ a b c z : K,
    sign (letter (a+b+c)) (letter z) =
      sign (letter a) (letter b) * sign (letter a) (letter c) *
      sign (letter b) (letter c) * sign (letter a) (letter z) *
      sign (letter b) (letter z) * sign (letter c) (letter z) := by
  decide +kernel

private lemma polar_words (a b c z : Fin k → K) :
    kernel (mapWord k (a+b+c)) (mapWord k z) =
      kernel (mapWord k a) (mapWord k b) * kernel (mapWord k a) (mapWord k c) *
      kernel (mapWord k b) (mapWord k c) * kernel (mapWord k a) (mapWord k z) *
      kernel (mapWord k b) (mapWord k z) * kernel (mapWord k c) (mapWord k z) := by
  unfold kernel
  simp only [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => polar (a i) (b i) (c i) (z i)

private def Compatible (S : Finset (Fin k → Fin 4)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, kernel x y = 1

private lemma close {S : Finset (Fin k → Fin 4)} (he : Compatible S)
    (hmax : ∀ T : Finset (Fin k → Fin 4), Compatible T → T.card ≤ S.card)
    {a b c : Fin k → K} (ha : mapWord k a ∈ S)
    (hb : mapWord k b ∈ S) (hc : mapWord k c ∈ S) : mapWord k (a+b+c) ∈ S := by
  let w := mapWord k (a+b+c)
  have hw (z) (hz : z ∈ S) : kernel w z = 1 := by
    obtain ⟨u,rfl⟩ := (mapWord k).surjective z
    unfold w
    rw [polar_words,he _ ha _ hb,he _ ha _ hc,he _ hb _ hc,
      he _ ha _ hz,he _ hb _ hz,he _ hc _ hz]
    norm_num
  by_contra hn
  apply (not_le_of_gt (Finset.card_lt_card (Finset.ssubset_insert hn)))
  apply hmax
  intro x hx y hy
  rcases Finset.mem_insert.mp hx with rfl|hx <;> rcases Finset.mem_insert.mp hy with rfl|hy
  · simp [kernel,sign]
  · exact hw _ hy
  · have symm : ∀ x y : Fin 4, sign x y = sign y x := by decide +kernel
    exact (Finset.prod_congr rfl (fun i _ => symm (x i) (w i))).trans (hw _ hx)
  · exact he x hx y hy

theorem odd_bound (l : ℕ) (S : Finset (Fin (l+l+1) → Fin 4))
    (he : ∀ x ∈ S, ∀ y ∈ S, kernel x y = 1) : S.card ≤ 2^(l+l) := by
  let k := l+l+1
  let U := Finset.univ.filter (Compatible (k := k))
  have hs : S ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  obtain ⟨T,hT,hm⟩ := Finset.exists_max_image U Finset.card ⟨S,hs⟩
  have ht := (Finset.mem_filter.mp hT).2
  have hmax : ∀ X : Finset (Fin k → Fin 4), Compatible X → X.card ≤ T.card :=
    fun X hx => hm X (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
  apply (hm S hs).trans
  by_cases h : T.Nonempty
  · obtain ⟨z,hz⟩ := h
    obtain ⟨c,rfl⟩ := (mapWord k).surjective z
    have inv (u : Fin k → K) : -u = u := by
      funext i
      exact (by decide +kernel : ∀ a : K, -a = a) (u i)
    have hcc : c + c = 0 := by simpa only [inv] using neg_add_cancel c
    let H : AddSubgroup (Fin k → K) :=
      { carrier := {u | mapWord k (u+c) ∈ T}
        zero_mem' := by simpa using hz
        add_mem' := by
          intro x y hx hy
          have hu := close ht hmax (a := x+c) (b := y+c) hx hy hz
          rw [show x+c+(y+c)+c = x+y+c by
                rw [show x+c+(y+c) = x+y+(c+c) by ac_rfl,hcc,add_zero]] at hu
          exact hu
        neg_mem' := by intro x hx; rw [inv]; exact hx }
    let f : H ≃ ↥T := Equiv.subtypeEquiv ((Equiv.addRight c).trans (mapWord k))
      (fun _ => Iff.rfl)
    have hdiv := H.card_addSubgroup_dvd_card
    rw [Nat.card_congr f,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,card_coe,
      card_fun,card_fin,card_prod,card_fin] at hdiv
    have hp : T.card ∣ 2^(2*k) := by rw [pow_mul]; exact hdiv
    obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hp
    have hh := strict (show Odd k from ⟨l,by unfold k; omega⟩) T ht
    rw [hr] at hh ⊢
    have hrk := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr (by unfold k at hrk; omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

#print axioms odd_bound
end Watson.Cover
