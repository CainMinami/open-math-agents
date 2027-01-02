import OMAReductions.R_oeis_a005234_R1
import Mathlib

/-!
# A second moment criterion for the primorial gap

For each exponent k ≥ 2 at most one k-th power fits into an interval
of width W above P when W² ≤ P. Summing the squared von Mangoldt
weights of these powers thus costs at most the sum of k⁻² times
log²(P+W). The finite cases use the A005234E checkpoint by worker r.
-/

open Finset Real
open scoped ArithmeticFunction

namespace OMA.R_oeis_a005234_R1_H1_R2

private theorem e_lt_three : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
private theorem e_gt : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9

/-- The bound holds for all primes `p ≤ 30`. -/
private theorem small : ∀ p : ℕ, p.Prime → p ≤ 30 → (primorial p + 1).Prime →
    ∃ q : ℕ, q.Prime ∧ primorial p + 1 < q ∧ (q : ℝ) < (primorial p : ℝ) + exp 1 * p := by
  have he := e_gt
  intro p hp h30 hpp
  interval_cases p <;> norm_num at hp
  · refine ⟨5, by norm_num, by decide, ?_⟩
    rw [show primorial 2 = 2 by decide]; push_cast; nlinarith
  · refine ⟨11, by norm_num, by decide, ?_⟩
    rw [show primorial 3 = 6 by decide]; push_cast; nlinarith
  · refine ⟨37, by norm_num, by decide, ?_⟩
    rw [show primorial 5 = 30 by decide]; push_cast; nlinarith
  · refine ⟨223, by norm_num, by decide, ?_⟩
    rw [show primorial 7 = 210 by decide]; push_cast; nlinarith
  · refine ⟨2333, by norm_num, by decide, ?_⟩
    rw [show primorial 11 = 2310 by decide]; push_cast; nlinarith
  · rw [show primorial 13 = 30030 by decide] at hpp; norm_num at hpp
  · rw [show primorial 17 = 510510 by decide] at hpp; norm_num at hpp
  · rw [show primorial 19 = 9699690 by decide] at hpp; norm_num at hpp
  · rw [show primorial 23 = 223092870 by decide] at hpp; norm_num at hpp
  · rw [show primorial 29 = 6469693230 by decide] at hpp; norm_num at hpp


/-- On a prime-free set in a short interval, even *all* higher powers
together contribute at most two thirds of a full log-square. -/
def H1 : Prop :=
  ∀ (P W : ℕ) (s : Finset ℕ), W^2 ≤ P →
    (∀ i ∈ s, P < i ∧ i ≤ P+W ∧ ¬ i.Prime) →
    (∑ i ∈ s, (Λ i)^2) ≤ (2/3:ℝ) * (Real.log (↑(P+W) : ℝ))^2

/-- The primorial dominates the square of the width, and the change
in logarithm across the interval absorbs the factor two thirds. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 30 < p →
    (3*p)^2 ≤ primorial p ∧
    (2/3:ℝ) * (Real.log (↑(primorial p+3*p) : ℝ))^2 ≤ (Real.log (primorial p : ℝ))^2

/-- Remaining local second moment estimate at Euclid primes. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 30 < p → (primorial p + 1).Prime →
    (Real.log (primorial p : ℝ))^2 <
      ∑ i ∈ (Ioo (primorial p+1) (primorial p+3*p)).filter
        (fun i : ℕ => (i : ℝ) < (primorial p : ℝ) + exp 1 * p), (Λ i)^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a005234_R1.H1 := by
  intro mass large growth p hp hp1
  rcases le_or_gt p 30 with h|h
  · exact small p hp h hp1
  obtain ⟨hw,hlog⟩ := large p hp h
  by_contra hn
  apply (growth p hp h hp1).not_ge
  refine le_trans (mass _ _ _ hw ?_) hlog
  intro i hi
  obtain ⟨hi,hh⟩ := mem_filter.mp hi
  obtain ⟨hi1,hi2⟩ := mem_Ioo.mp hi
  exact ⟨by omega,hi2.le,fun pr => hn ⟨i,pr,hi1,hh⟩⟩

/-- Any one prime in the requested range already gives strict growth. -/
theorem necessary (h : OMA.R_oeis_a005234_R1.H1) : H3 := by
  intro p hp _ hp1
  obtain ⟨q,hq,hlo,hhi⟩ := h p hp hp1
  have hu : (q:ℝ) < (primorial p:ℝ) + 3*p := by
    have he := mul_le_mul_of_nonneg_right e_lt_three.le (Nat.cast_nonneg p : (0:ℝ) ≤ p)
    linarith
  have hqn : q < primorial p+3*p := by exact_mod_cast hu
  have pp := primorial_pos p
  have hl := Real.log_lt_log (show (0:ℝ) < primorial p by positivity)
    (show (primorial p:ℝ) < q by exact_mod_cast (show primorial p < q by omega))
  have hn := Real.log_nonneg (show (1:ℝ) ≤ primorial p by exact_mod_cast (show 1 ≤ primorial p from pp))
  refine lt_of_lt_of_le (b:=(Λ q)^2) ?_ (Finset.single_le_sum
    (f:=fun i : ℕ => (Λ i)^2) (fun i _ => sq_nonneg _) (mem_filter.mpr
      ⟨mem_Ioo.mpr ⟨hlo,hqn⟩,hhi⟩))
  rw [ArithmeticFunction.vonMangoldt_apply_prime hq]
  exact pow_lt_pow_left₀ hl hn (by decide)

end OMA.R_oeis_a005234_R1_H1_R2

