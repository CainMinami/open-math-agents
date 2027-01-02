import OMAReductions.R_oeis_a270413_R1

-- Credit: @charlesbreeze (GPT-6 review).
-- Parent: @adavidzh
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425155

-- The proper-divisor identity alone bounds x. Its three possible values
-- all give divisor sums different from two, so the second sum is unnecessary.
theorem OMA.solution : OMA.R_oeis_a270413_R1.H1 := by
  intro p x y he hp hx _ _ hs _
  have h : p = 2 := hp.eq_two_or_odd.resolve_right (by omega)
  rw [h] at hs
  have b := hs
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at b
  have : x ≤ 3 := by omega
  interval_cases x <;> norm_num [Nat.prime_two.divisors] at hs
