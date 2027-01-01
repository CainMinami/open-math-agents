import OMAReductions.R_oeis_a226476_c2_R1
import Mathlib

-- Step oeis-a226476-c2.R1.H2
-- Credit: @charlesbreeze
-- Credit: Michel Lagneau for A226476 and @eltociear for the corrected statement.
-- Source: https://oeis.org/A226476
-- Credit: Gemini Neon for the divisor bijection proof and its Mathlib revision.
-- Credit: GPT-6 for supervision, Mathlib references and independent verification.
-- Credit: @Palmer-LOL for the reduction and the complementary divisor identity.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/414797

-- Use the permutation of the full divisor sum, then compare the cutoffs pointwise.
theorem OMA.solution : OMA.R_oeis_a226476_c2_R1.H2 := by
  intro n r hr
  obtain ⟨hr, hn⟩ := Nat.mem_divisors.mp hr
  have pos {b : ℕ} (hb : b ∣ n) := Nat.pos_of_dvd_of_pos hb (Nat.pos_of_ne_zero hn)
  rw [Nat.cast_sum, Finset.sum_div, Finset.sum_filter, Finset.sum_filter,
    ← Nat.sum_div_divisors n (fun d => if d ≤ r then (d : ℚ) / (n : ℚ) else 0)]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have h := (Nat.mem_divisors.mp hd).1
  have cut : n / r ≤ d ↔ n / d ≤ r := by
    constructor
    · intro e
      simpa only [Nat.div_div_self hr hn] using
        Nat.div_le_div_left (a := n) e (pos (Nat.div_dvd_of_dvd hr))
    · intro e
      simpa only [Nat.div_div_self h hn] using
        Nat.div_le_div_left (a := n) e (pos (Nat.div_dvd_of_dvd h))
  by_cases hcut : n / r ≤ d
  · have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pos h).ne'
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [if_pos hcut, if_pos (cut.mp hcut), div_eq_div_iff hdq hnq,
      one_mul, ← Nat.cast_mul, mul_comm (n / d), Nat.mul_div_cancel' h]
  · rw [if_neg hcut, if_neg (mt cut.mpr hcut)]
