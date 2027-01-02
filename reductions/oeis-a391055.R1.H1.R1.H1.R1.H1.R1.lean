import OMAReductions.R_oeis_a391055_R1_H1_R1_H1_R1
import Mathlib

/-! A two-adic estimate for the visits to a growth class.

At a transition with 2q = 3p+1 the excess of the valuation of p+1
over two drops by exactly the indicator of p = 7 mod 8. All other
steps contribute only the excess at their destination to our upper
bound. H4 tests one product over these other steps.
-/

open OMA.S_oeis_a391055 Finset

namespace OMA.R_oeis_a391055_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop := ∀ p q : ℕ, 3*p+1 = 2*q →
  let V := fun t : ℕ => (t+1).factorization 2 - 2
  (if p%8 = 7 then 1 else 0) + V q = V p

def H2 : Prop := ∀ (V : ℕ → ℕ) (u : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P],
  V 0 = 0 →
  (∀ i, (if P i then 1 else 0) + V (i+1) ≤ V i + u i) →
  ∀ j, #{i ∈ range j | P i} + V j ≤ ∑ i ∈ range j, u i

def H3 : Prop := ∀ (a : ℕ → ℕ) (S : Finset ℕ) (j : ℕ),
  (¬2^(j+1) ∣ (∏ i ∈ S, (a i+1) / Nat.gcd (a i+1) 4)^4) ↔
    4 * (∑ i ∈ S, ((a i+1).factorization 2 - 2)) ≤ j

def H4 : Prop := ∀ x : ℕ, 512 < x → (3*x+1).Prime → 512 < gpf (9*x+4) → x%4 = 0 →
  let u := fun i : ℕ => f^[i] (3*x+1)
  ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧
    ¬2^(j+1) ∣ (∏ i ∈ range j with 3*u i+1 ≠ 2*u (i+1),
      (u (i+1)+1) / Nat.gcd (u (i+1)+1) 4)^4

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a391055_R1_H1_R1_H1_R1.H1 := by
  intro step telescope valu bound x hx hp hg hr u N
  obtain ⟨j,hN,hj⟩ := bound x hx hp hg hr N
  let V := fun i => (u i+1).factorization 2 - 2
  let R := fun i => 3*u i+1 ≠ 2*u (i+1)
  let P := fun i => u i%8 = 7 ∧ ¬(u i%5 = 3 ∨ u i%7 = 2)
  let : DecidablePred R := fun i => by unfold R; infer_instance
  let : DecidablePred P := fun i => by unfold P; infer_instance
  let w := fun i => if R i then V (i+1) else 0
  have h0 : V 0 = 0 := by
    have hu : u 0 = 3*x+1 := rfl
    have h : ¬2^3 ∣ u 0+1 := by omega
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (by omega)] at h
    unfold V
    omega
  have hs (i : ℕ) : (if P i then 1 else 0) + V (i+1) ≤ V i + w i := by
    by_cases hi : R i
    · have hv : (if P i then 1 else 0) ≤ V i := by
        split
        · rename_i hh
          have hd : 2^3 ∣ u i+1 := by have := hh.1; omega
          rw [Nat.prime_two.pow_dvd_iff_le_factorization (by omega)] at hd
          unfold V
          omega
        · exact Nat.zero_le _
      exact Nat.add_le_add hv (by simp [w,hi])
    · have he : 3*u i+1 = 2*u (i+1) := not_not.mp hi
      have ht : (if u i%8 = 7 then 1 else 0) + V (i+1) = V i := step _ _ he
      by_cases h : P i
      · rw [if_pos h.1] at ht
        rw [if_pos h,ht]
        exact Nat.le_add_right _ _
      · rw [if_neg h]
        omega
  have ht := telescope V w P h0 hs j
  have hc := (valu (fun i => u (i+1)) ((range j).filter R) j).mp hj
  rw [sum_filter] at hc
  refine ⟨j,hN,?_⟩
  exact (Nat.mul_le_mul_left 4 (le_trans (Nat.le_add_right _ _) ht)).trans hc

end OMA.R_oeis_a391055_R1_H1_R1_H1_R1_H1_R1
