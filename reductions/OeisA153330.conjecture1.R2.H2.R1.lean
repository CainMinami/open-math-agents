import OMAReductions.R_OeisA153330_conjecture1_R2
import Mathlib

/-!
The odd classes 3 modulo 4 and 13 modulo 16 both map to the single
progression 9i+8. Combine their disjoint preimages with the even
preimages obtained by doubling. The resulting count recurrence
turns five sixths on that progression into a strict overall majority.
Only finite stopping tests on the progression enter the remaining bound.
-/

namespace OMA.R_OeisA153330_conjecture1_R2_H2_R1

open Filter Finset OeisA153330
open scoped Classical

def H1 : Prop :=
  ∀ i : ℕ, collatzStep^[4] (4*i+3) = 9*i+8 ∧ collatzStep^[6] (16*i+13) = 9*i+8

def H2 : Prop :=
  ∀ P : ℕ → Prop, (∀ i, P i → P (2*i)) →
    (∀ i, P (9*i+8) → P (4*i+3) ∧ P (16*i+13)) →
    let S := fun n => ((Icc 1 n).filter P).card
    let G := fun t => ((range t).filter fun i => P (9*i+8)).card
    ∀ n : ℕ, S (n/2) + G (n/4) + G (n/16) ≤ S n

def H3 : Prop :=
  ∀ (S G : ℕ → ℕ) (C : ℕ),
    (∀ n, S (n/2) + G (n/4) + G (n/16) ≤ S n) →
    (∀ t, 5*t ≤ 6*G t + C) →
    ∃ N : ℕ, ∀ n ≥ N, 101*n ≤ 200*S n

def H4 : Prop :=
  ∃ C : ℕ, ∀ t : ℕ, 5*t ≤ 6*((range t).filter fun i =>
    ∃ k ≤ t, collatzStep^[k] (9*i+8) = 1).card + C

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA153330_conjecture1_R2.H2 := by
  rintro paths count boost ⟨C,fast⟩
  let P := fun i : ℕ => ∃ k : ℕ, collatzStep^[k] i = 1
  let S := fun n => ((Icc 1 n).filter P).card
  let G := fun t => ((range t).filter fun i => P (9*i+8)).card
  have pull (x y l : ℕ) (he : collatzStep^[l] x = y) (hy : P y) : P x := by
    obtain ⟨k,hk⟩ := hy
    exact ⟨k+l,by rw [Function.iterate_add_apply,he,hk]⟩
  have ev (i) : P i → P (2*i) := by
    apply pull _ _ 1
    simp [collatzStep]
  have odd (i) (hi : P (9*i+8)) : P (4*i+3) ∧ P (16*i+13) :=
    ⟨pull _ _ _ (paths i).1 hi,pull _ _ _ (paths i).2 hi⟩
  have many (t) : 5*t ≤ 6*G t + C := by
    refine (fast t).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card ?_)) _)
    intro i hi
    obtain ⟨ht,k,_,hk⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ht,k,hk⟩
  obtain ⟨N,bound⟩ := boost S G C (count P ev odd) many
  change 1/2 < atTop.liminf (fun n : ℕ => (S n : ℝ)/n)
  refine lt_of_lt_of_le (show (1:ℝ)/2 < 101/200 by norm_num) ?_
  apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (x := (1:ℝ))
    (fun n => (OMA.R_OeisA153330_conjecture1_R2.prop_mem P n).2))
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀ hn').mpr
  have h : (101:ℝ)*n ≤ 200*(S n:ℝ) := by exact_mod_cast bound n (by omega)
  linarith

end OMA.R_OeisA153330_conjecture1_R2_H2_R1
