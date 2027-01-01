import OMAReductions.R_oeis_a007497_R1_H3_R2_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a007497 ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a007497_R1_H3_R2_H2_R1_H2_R1.H2 := by
  intro n hn
  have hpos (i : ℕ) : 0 < a (i+1) := by
    induction i with
    | zero => exact Nat.zero_lt_two
    | succ i ih => exact sigma_pos 1 _ ih.ne'
  refine ⟨hpos n, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  have he : a (k+1+1) = ∏ r ∈ (a (k+1)).primeFactors,
        ∑ j ∈ Finset.range ((a (k+1)).factorization r + 1), r^j := by
    change sigma 1 (a (k+1)) = _
    simpa only [mul_one] using sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) (hpos k).ne'
  intro q
  have hnz := (hpos (k+1)).ne'
  rw [he] at hnz ⊢
  exact Nat.factorization_prod_apply (Finset.prod_ne_zero_iff.mp hnz)

