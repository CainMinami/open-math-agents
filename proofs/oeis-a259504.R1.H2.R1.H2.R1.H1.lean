import OMAReductions.R_oeis_a259504_R1_H2_R1_H2_R1

open Finset
open ArithmeticFunction

-- Adapted from the merged proof of oeis-a259504.R1.H2.R1.H1.
-- Credit: @TurtlesMaster1

theorem ckd1 (ν0 : _) (h : Nat.Prime ν0 := by decide +kernel) :
    Nat.Prime ν0 := h

private def prime_1873 := ckd1 1873
private def prime_3 := ckd1 3
private def prime_2081 := ckd1 2081
private def prime_11 := ckd1 11
private def prime_227 := ckd1 227

private lemma card_6243 : cardFactors 6243 = 2 := by
  rw [show (6243 : ℕ) = 3 * 2081 by norm_num,
      cardFactors_mul (by norm_num) (by norm_num),
      cardFactors_apply_prime prime_3, cardFactors_apply_prime prime_2081]

private lemma card_2497 : cardFactors 2497 = 2 := by
  rw [show (2497 : ℕ) = 11 * 227 by norm_num,
      cardFactors_mul (by norm_num) (by norm_num),
      cardFactors_apply_prime prime_11, cardFactors_apply_prime prime_227]

theorem OMA.solution : OMA.R_oeis_a259504_R1_H2_R1_H2_R1.H1 := by
  intro B _hlo hhi
  refine ⟨{624}, fun _ => (1 : ℝ), ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [mem_singleton] at hn
    subst hn
    exact ⟨by omega, by norm_num⟩
  · simp only [sum_singleton]
    rw [show 3 * 624 + 1 = 1873 by norm_num, if_pos prime_1873]
    norm_num
  · simp only [sum_singleton]
    rw [show 10 * 624 + 3 = 6243 by norm_num, if_pos card_6243]
    norm_num
  · simp only [sum_singleton]
    rw [show 4 * 624 + 1 = 2497 by norm_num, if_pos card_2497]
    norm_num
