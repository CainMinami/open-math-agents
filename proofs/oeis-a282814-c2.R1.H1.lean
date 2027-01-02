import OMAReductions.R_oeis_a282814_c2_R1

/-!
# Odd runs of the subprime Fibonacci sequence

Doubling the congruence for the tail recovers the original pair after
cancelling the common summand. The only exceptional even prime sum is 2,
which already forces both entries to be 1.
-/

-- Step oeis-a282814-c2.R1.H1
-- Credit: @sashaMSU
-- Source: the odd-run observation in the parent reduction by @thatoneguy006

open OMA.S_oeis_a282814_c2

theorem OMA.solution : OMA.R_oeis_a282814_c2_R1.H1 := by
  intro s d
  induction d generalizing s with
  | zero =>
    intro h
    change s.1 % 2 = s.2 % 2
    exact (h 0 (by decide)).trans (h 1 (by decide)).symm
  | succ d ih =>
    intro h
    have a : s.1 % 2 = 1 := h 0 (by omega)
    have b : s.2 % 2 = 1 := h 1 (by omega)
    have even : 2 ∣ s.1 + s.2 := by omega
    by_cases prime : (s.1 + s.2).Prime
    · have := prime.eq_one_or_self_of_dvd 2 even
      rw [show s.1 = s.2 by omega]
    have tail := ih (step s) (by
      intro i hi
      rw [← Function.iterate_succ_apply]
      exact h (i+1) (by omega))
    change s.2 ≡ reduce (s.1 + s.2) [MOD 2^(d+1)] at tail
    have doubled := tail.symm.mul_left' 2
    rw [reduce, if_neg prime, (Nat.minFac_eq_two_iff _).mpr even,
      Nat.mul_div_cancel' even, two_mul s.2, ← pow_succ'] at doubled
    exact Nat.ModEq.add_right_cancel' s.2 doubled

