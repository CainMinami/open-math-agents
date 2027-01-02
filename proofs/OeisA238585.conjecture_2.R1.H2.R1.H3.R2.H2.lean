import OMAReductions.R_OeisA238585_conjecture_2_R1_H2_R1_H3_R2
import Mathlib

/-! Separation of primes from higher prime powers using a von Mangoldt moment. -/

open Finset
open scoped ArithmeticFunction.vonMangoldt

private theorem dampD : ∀ m : ℕ, 1 < m → ¬ m.Prime → ∀ k : ℕ, 2 ≤ k →
    (Λ m / Real.log (m:ℝ))^k ≤ 1/4 ∧
    (¬ IsSquare m → (Λ m / Real.log (m:ℝ))^k ≤ (1/3:ℝ)^k) := by
  intro m _ hnp k hk
  by_cases hpow : IsPrimePow m
  · obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
    have hj2 : 2 ≤ j := by
      by_contra! hj'
      have : j = 1 := by omega
      rw [this,pow_one] at hnp
      exact hnp hp
    have hl := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
    have hj0 : (0:ℝ) < j := by exact_mod_cast hj
    have heq : Λ (p^j) / Real.log ((p^j:ℕ):ℝ) = 1 / (j:ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow hj.ne',
        ArithmeticFunction.vonMangoldt_apply_prime hp,Nat.cast_pow,Real.log_pow]
      field_simp
    rw [heq]
    constructor
    · have hu : 1/(j:ℝ) ≤ 1/2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hj2)
      calc
        _ ≤ (1/2:ℝ)^k := pow_le_pow_left₀ (by positivity) hu _
        _ ≤ (1/2:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = _ := by norm_num
    · intro hns
      have hj3 : 3 ≤ j := by
        by_contra! he
        have : j=2 := by omega
        exact hns ⟨p,by rw [this,pow_two]⟩
      exact pow_le_pow_left₀ (by positivity)
        (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hj3)) k
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow,zero_div,zero_pow (by omega : k ≠ 0)]
  exact ⟨by norm_num,fun _ => by positivity⟩

theorem OMA.solution : OMA.R_OeisA238585_conjecture_2_R1_H2_R1_H3_R2.H2 := dampD
