import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H1_R2
import Mathlib

/-! Clear the denominators before rounding the lower bound. -/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro n hn hne hit
  let D := ∏ p ∈ n.primeFactors, (p-1)
  let P := ∏ p ∈ n.primeFactors, p
  have large (p : ℕ) (hp : p ∈ n.primeFactors) : 2 ≤ p :=
    (Nat.prime_of_mem_primeFactors hp).two_le
  have pos : 0 < D := Finset.prod_pos (fun p hp => by have := large p hp; omega)
  have strict : D < n := by
    have h : D < P := by
      apply Finset.prod_lt_prod_of_nonempty _ _ hne
      · intro p hp
        have := large p hp
        omega
      · intro p hp
        have := large p hp
        omega
    exact h.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))
  have bound : σ 1 n * D ≤ n * P := by
    calc
      σ 1 n * D = ∏ p ∈ n.primeFactors,
          (∑ i ∈ range (n.factorization p + 1), p ^ i) * (p - 1) := by
        rw [sigma_one_apply, Nat.sum_divisors hn,prod_mul_distrib]
      _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p * p := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        rw [geom_sum_mul_of_one_le (show 1 ≤ p by have := large p hp; omega),pow_succ]
        exact Nat.sub_le _ _
      _ = n * P := by
        rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn]
  have h : 2 * D ≤ P := by
    by_contra! hlt
    have hle := Nat.mul_le_mul_left n (show P + 1 ≤ 2 * D by omega)
    nlinarith [congrArg (fun t => t * D) hit]
  rw [Finset.prod_div_distrib,le_div_iff₀]
  · have hq : ((2 * D : ℕ) : ℚ) ≤ (P : ℚ) := Nat.cast_le.mpr h
    simpa only [D, P, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_prod] using hq
  · exact_mod_cast pos
