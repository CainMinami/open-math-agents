import OMAReductions.R_OeisA238585_conjecture_2_R1_H2_R1_H3_R2
import Mathlib

/-! Separation of primes from higher prime powers using a von Mangoldt moment. -/

open Finset
open scoped ArithmeticFunction.vonMangoldt

private theorem controlD : ∀ (n : ℕ) (S : Finset ℕ) (g : ℕ → ℝ) (E : Finset ℕ),
    44 < n → S.card ≤ n → E.card ≤ 1 →
    (∀ i ∈ S, g i ≤ (if i ∈ E then (1/4:ℝ) else 0) + (1/3:ℝ)^(Nat.log 3 (4*n)+1)) →
    (∑ i ∈ S, g i) < 1/2 := by
  intro n S g E _ hS hE hg
  let k := Nat.log 3 (4*n)+1
  have hpow : 4*n < 3^k := Nat.lt_pow_succ_log_self (by decide) _
  have hc : ((S.filter (fun i => i ∈ E)).card:ℝ) ≤ 1 := by
    have hsub : S.filter (fun i => i ∈ E) ⊆ E := fun _ h => (mem_filter.mp h).2
    exact_mod_cast (card_le_card hsub).trans hE
  have hsmall : (S.card:ℝ)*(1/3:ℝ)^k < 1/4 := by
    have hn : 4*(S.card:ℝ) < (3:ℝ)^k := by
      exact_mod_cast (show 4*S.card < 3^k by omega)
    rw [div_pow,one_pow,← mul_div_assoc,lt_div_iff₀ (by norm_num)]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  calc
    _ ≤ ∑ i ∈ S, ((if i ∈ E then (1/4:ℝ) else 0) + (1/3:ℝ)^k) :=
      sum_le_sum hg
    _ = ((S.filter (fun i => i ∈ E)).card:ℝ) * (1/4) + (S.card:ℝ)*(1/3:ℝ)^k := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    _ < _ := by linarith

theorem OMA.solution : OMA.R_OeisA238585_conjecture_2_R1_H2_R1_H3_R2.H3 := controlD
