import Watson.DelayMass

/-!
# Controlling the fraction of edges changed

The two incidence supports differ by moving two ones. The block length
is at most the number of letters. The number of ones is quadratic in
that number, so the fraction of lost edges can be made arbitrarily small.
-/
namespace Watson.Delay.Pair
open Fintype
open scoped Classical
variable {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V]

def both (A B : X → X → Prop) (x y : X) := A x y ∧ B x y

def close (N : ℕ) (A B : X → X → Prop) :=
  N * card (Supp A) ≤ N * card (Supp (both A B)) + card (Supp A)

lemma tensor_close (F : Y → Y → Prop) {A B : X → X → Prop} {N : ℕ}
    (h : close N A B) : close N (tensor F A) (tensor F B) := by
  have he : both (tensor F A) (tensor F B) = tensor F (both A B) := by
    funext x y
    exact propext ⟨fun g => ⟨g.1.1,g.1.2,g.2.2⟩,fun g => ⟨⟨g.1,g.2.1⟩,g.1,g.2.2⟩⟩
  unfold close at *
  rw [he,tensor_count,tensor_count,mul_left_comm N,mul_left_comm N,← mul_add]
  exact Nat.mul_le_mul_left _ h

private lemma estimate (a j : ℕ) (e : a = j+2) (n : ℕ) :
    a * a^n ≤ a * j^n + n*2*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : j^n ≤ a^n := Nat.pow_le_pow_left (by omega) _
    calc
      _ = (a*a^n)*a := by rw [pow_succ,mul_assoc]
      _ ≤ (a*j^n + n*2*a^n)*a := Nat.mul_le_mul_right _ ih
      _ = a*j^(n+1) + n*2*a^(n+1) + 2*a*j^n := by
        rw [e,pow_succ,pow_succ]; ring
      _ ≤ a*j^(n+1) + n*2*a^(n+1) + 2*a*a^n :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
      _ = _ := by rw [pow_succ a]; ring

private lemma loss (N a j n : ℕ) (e : a = j+2) (h : N*(n*2) ≤ a) :
    N * a^n ≤ N * j^n + a^n := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
  calc
    _ = N * (a*a^n) := mul_left_comm _ _ _
    _ ≤ N * (a*j^n + n*2*a^n) := Nat.mul_le_mul_left _ (estimate a j e n)
    _ = a * (N*j^n) + N*(n*2)*a^n := by ring
    _ ≤ a * (N*j^n) + a*a^n := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
    _ = _ := (mul_add _ _ _).symm

private noncomputable def common (p : Four V) (e : K V) :=
  if e = blank p then (∅ : Finset V) else e.val

omit [Fintype V] in
private lemma same (p : Four V) (r : Option V) (e : K V) :
    inc (common p) r e ↔ inc (orig V) r e ∧ inc (change p) r e := by
  by_cases hb : e = blank p
  · subst e; cases r <;> simp [inc,common]
  have he : e.val ⊆ change p e := by
    by_cases hw : e = wide p
    · subst e; rw [four]; simp [wide,edge,quad]
    · simp [change,hb,hw]
  simp only [inc,common,ite_eq_right hb,orig]
  exact ⟨fun h => ⟨h,fun x hx => he (h x hx)⟩,And.left⟩

private lemma common_count (p : Four V) :
    card (Supp (inc (orig V))) = card (Supp (inc (common p))) + 2 := by
  have aux (e : K V) : (orig V e).card + 1 =
      ((common p e).card + 1) + (if e = blank p then 2 else 0) := by
    rw [show (orig V e).card = 2 from e.property]
    by_cases h : e = blank p
    · simp [h,common]
    · simp [common,h,e.property]
  rw [inc_count,inc_count]
  simpa [Finset.sum_add_distrib] using
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => aux e)

theorem overlap (p : Four V) (b N : ℕ) (hb : b ≤ card V) (hn : 8*N+1 ≤ card V) :
    close N (power (lift (orig V)) b) (power (lift (change p)) b) := by
  have he : both (power (lift (orig V)) b) (power (lift (change p)) b) =
      power (lift (common p)) b := by
    funext x y
    apply propext
    simp only [both,power,lift,same]
    exact ⟨fun h i => ⟨⟨(h.1 i).1,(h.2 i).1⟩,(h.1 i).2,(h.2 i).2⟩,
      fun h => ⟨fun i => ⟨(h i).1.1,(h i).2.1⟩,fun i => ⟨(h i).1.2,(h i).2.2⟩⟩⟩
  unfold close
  rw [he,power_count,power_count,lift_count,lift_count,← pow_mul,← pow_mul]
  apply loss _ _ _ _ (common_count p)
  have ha : card (Supp (inc (orig V))) = (card V * (card V - 1) / 2) * 3 := by
    rw [inc_count]
    have h (e : K V) : (orig V e).card + 1 = 3 := by rw [orig,e.property]
    simp [h,K,Nat.choose_two_right]
  have h := Nat.mul_le_mul hb (show 8*N ≤ card V - 1 by omega)
  rw [ha]
  rw [show b * (8*N) = 2*(N*(2*b*2)) by ring] at h
  omega

end Watson.Delay.Pair
