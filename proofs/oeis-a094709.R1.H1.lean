import OMAReductions.R_oeis_a094709_R1
import Mathlib

-- Credit: @wqty123
-- Shorter proof: @xav999

theorem OMA.solution : OMA.R_oeis_a094709_R1.H1 := by
  intro n hn hu
  refine ⟨min (n - 1) 1, ?_⟩
  interval_cases n <;>
    simp only [OMA.S_oeis_a094709.primorial, Finset.prod_range_succ,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five] <;>
    decide
