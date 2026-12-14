import Watson.WatsonHoles

/-!
# A strict gap between covers and partitions on the single-wildcard layer

For n ≥ 4 and k ≥ n the covering number is strictly smaller than the
partition number, which in turn is strictly smaller than the row count.
The contradiction uses just three coordinates. Starting at a missing
word, take two steps to a present word, then complete the third coordinate
to another missing word. They would have opposite membership in one cube.
-/
namespace Watson.Cover
open Fintype
open scoped Classical
variable {m d : ℕ} {Q : Type} [Fintype Q]
  {R : Q → Row m d → Prop} {C : Q → Col m d → Prop} {v : Q → Word m d}

private lemma third (hd : 2 ≤ d) (x y : Fin (d+1)) : ∃ z, z ≠ x ∧ z ≠ y := by
  let a : Fin (d+1) := ⟨0,by omega⟩
  let b : Fin (d+1) := ⟨1,by omega⟩
  let c : Fin (d+1) := ⟨2,by omega⟩
  by_contra! h
  have ha := h a
  have hb := h b
  have hc := h c
  have h1 : a ≠ b := by simp [a,b]
  have h2 : a ≠ c := by simp [a,c]
  have h3 : b ≠ c := by simp [b,c]
  grind

theorem no_tight_partition (h : Tight R C) (p : Partition (layer m d) Q R C) : False := by
  obtain ⟨v,c⟩ := h.centers
  have hd := h.hd
  have hk := h.hk
  have h1 : 1 ≤ d := by omega
  let i : Fin (m+1) := ⟨0,by omega⟩
  let j : Fin (m+1) := ⟨1,by omega⟩
  let l : Fin (m+1) := ⟨2,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hil : i ≠ l := by simp [i,l]
  have hjl : j ≠ l := by simp [j,l]
  obtain ⟨x,hx,_⟩ := c.missing_exists p h1 h.size (fun _ => 0) i
  obtain ⟨a,ha,_⟩ := third (by omega) (x i) (x i)
  let y := Function.update x i a
  have xy : line x y i := fun b hb => by simp [y,hb]
  have nx : x i ≠ y i := by simpa [y] using ha.symm
  obtain ⟨u,hu,yu⟩ := c.missing_exists p h1 h.size y j
  obtain ⟨b,hb,hbu⟩ := third (by omega) (y j) (u j)
  let z := Function.update y j b
  have yz : line y z j := fun a ha => by simp [z,ha]
  have ny : y j ≠ z j := by simpa [z] using hb.symm
  obtain ⟨w,hw,zw⟩ := c.missing_exists p h1 h.size z l
  have nz : z l ≠ w l := by
    intro hz
    have ze : z = w := by
      funext t
      exact if ht : t = l then ht.symm ▸ hz else zw t ht
    have ew : w = u := by
      apply c.missing_unique p h1 hw hu (i := j)
      intro t ht
      rw [← ze, ← yz t ht, yu t ht]
    apply hbu
    calc
      b = z j := by simp [z]
      _ = u j := congrFun (ze.trans ew) j
  obtain ⟨e,ex,ew⟩ := same_column h1 x w
  have ey : incident y e := by
    intro t
    by_cases ht : t = i
    · subst t
      rw [yz i hij,zw i hil]
      exact ew i
    · rw [← xy t ht]
      exact ex t
  have ez : incident z e := by
    intro t
    by_cases ht : t = j
    · subst t
      rw [zw j hjl]
      exact ew j
    · rw [← yz t ht]
      exact ey t
  have sy : selected C v e y :=
    (c.flip p (show line y x i from fun t ht => (xy t ht).symm) nx.symm ey ex).mpr
      (fun ⟨q,_,hq⟩ => hx ⟨q,hq⟩)
  have sz : selected C v e z :=
    (c.flip p zw nz ez ew).mpr (fun ⟨q,_,hq⟩ => hw ⟨q,hq⟩)
  exact (c.flip p yz ny ey ez).mp sy sz

theorem separation (m d : ℕ) (hd : 3 ≤ d) (hk : d ≤ m) :
    IsLeast {n | HasCover (layer m d) n} (d * (d+1)^m) ∧
    d * (d+1)^m < binaryRank (layer m d) ∧
    binaryRank (layer m d) < (m+1) * (d+1)^m := by
  refine ⟨?_,?_,(partition_cutoff m d (by omega)).mpr hk⟩
  · simpa only [min_eq_right (Nat.le_succ_of_le hk)] using exact_cover m d (by omega)
  · by_contra! hn
    obtain ⟨Q,fi,R,C,hc,p⟩ := rank_attained (layer m d)
    exact no_tight_partition ⟨hd,hk,hc.trans hn,p.1,fun r e he => (p.2 r e he).exists⟩ p

#print axioms separation
end Watson.Cover
