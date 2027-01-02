import OMAReductions.R_oeis_a345755_R1

-- Reduction oeis-a345755.R1.H1.R1 of step oeis-a345755.R1.H1
-- Credit: @darekkasan
/-!
The finite range ends at the exact boundary 65536 * 16^2 = 16777216.
At a lower endpoint x above the cutoff, the interval width dominates
max(log x, 6 log x / 5 - 4)^2. The second term lets the coefficient
of log^2 x grow to 36/25. This explicit gap hypothesis is conjectural.
A big-O bound with an unspecified constant would not justify this step.
-/

namespace OMA.R_oeis_a345755_R1_H1_R1

open OMA.S_oeis_a345755 Real

def H1 : Prop := ∀ n : ℕ, 0 < n → n < 65536 → HasPrime n 2

def H2 : Prop := ∀ x : ℝ, 16777216 ≤ x →
  ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + (max (log x) (6/5 * log x - 4))^2

lemma log_bound (t : ℝ) (ht : 16 ≤ t) :
    t * log 2 + 2 * log t ≤ 33/40 * t + 18/5 := by
  have hp : 0 < t := by linarith
  have h := log_le_sub_one_of_pos (show 0 < t / 16 by positivity)
  rw [log_div hp.ne' (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow] at h
  norm_num at h
  nlinarith [mul_le_mul_of_nonneg_left (show log 2 ≤ 7 / 10 by linarith [log_two_lt_d9]) hp.le,
    log_two_lt_d9]

lemma width (x : ℝ) (hx : 65536 ≤ x) :
    16777216 ≤ x * (log x / log 2)^2 ∧
    x * (log x / log 2)^2 +
      (max (log (x * (log x / log 2)^2)) (6/5 * log (x * (log x / log 2)^2) - 4))^2 ≤
      (x+1) * (log (x+1) / log 2)^2 := by
  have hp : 0 < x := by linarith
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let t := log x / log 2
  let u := log (x+1) / log 2
  have he : t * log 2 = log x := div_mul_cancel₀ _ h2.ne'
  have ht : 16 ≤ t := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 65536) hx
    rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, log_pow] at h
    norm_num at h
    exact (le_div_iff₀ h2).2 h
  have tp : 0 < t := by linarith
  have base : 16777216 ≤ x * t^2 := by
    have hsq : (256 : ℝ) ≤ t^2 := by nlinarith
    exact le_trans (by norm_num : (16777216 : ℝ) ≤ 65536 * 256)
      (mul_le_mul hx hsq (by norm_num) hp.le)
  refine ⟨base, ?_⟩
  have upper : log (x * t^2) ≤ 33/40 * t + 18/5 := by
    rw [log_mul hp.ne' (by positivity), log_pow]
    push_cast
    linarith [log_bound t ht]
  let y := max (log (x*t^2)) (6/5 * log (x*t^2) - 4)
  have lower : 0 ≤ y := le_max_of_le_left (log_nonneg (by linarith))
  have hy : y ≤ t + 1 := max_le (by linarith) (by linarith)
  have inc : 1 ≤ (x+1) * (log (x+1) - log x) := by
    have h := one_sub_inv_le_log_of_pos (show 0 < (x+1)/x by positivity)
    rw [log_div (by positivity) hp.ne', inv_div] at h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ x+1 by positivity)
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ (show x+1 ≠ 0 by positivity),
      add_sub_cancel_left] at h'
  have gain : 4/3 ≤ (x+1) * (u-t) := by
    dsimp [u, t]
    rw [← sub_div, ← mul_div_assoc, le_div_iff₀ h2]
    linarith [log_two_lt_d9]
  change x * t^2 + y^2 ≤ (x+1) * u^2
  calc
    _ ≤ x*t^2 + (t+1)^2 := by gcongr
    _ ≤ (x+1)*u^2 := by
      nlinarith only [ht, mul_le_mul_of_nonneg_left gain tp.le,
        mul_nonneg (show 0 ≤ x+1 by positivity) (sq_nonneg (u-t))]

theorem main : H1 → H2 → OMA.R_oeis_a345755_R1.H1 := by
  intro small gaps n hn
  by_cases h : n < 65536
  · exact small n hn h
  have hx : (65536 : ℝ) ≤ n := by exact_mod_cast le_of_not_gt h
  obtain ⟨a, b⟩ := width n hx
  obtain ⟨p, hp, lo, hi⟩ := gaps _ a
  refine ⟨p, hp, ?_, ?_⟩
  · simpa only [boundary, Real.rpow_two] using lo
  · simpa only [boundary, Real.rpow_two, Nat.cast_add, Nat.cast_one] using hi.trans b

end OMA.R_oeis_a345755_R1_H1_R1
