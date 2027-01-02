import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R2
import Mathlib

-- Credit: @Whiteoak789
-- Credit: @dogaozden
-- Source: adapted from @dogaozden's proof of Firoozbakht.firoozbakht_conjecture.R1.H1

private theorem key (a b m : ℕ) (h : a ^ (m + 1) < b ^ (m + 2)) :
    (a : ℝ) ^ (1 / (((m + 1 : ℕ) : ℝ) + 1)) < (b : ℝ) ^ (1 / ((m : ℝ) + 1)) := by
  have e : ∀ (c : ℕ) (k : ℕ) (x : ℝ), (k : ℝ) * (((m : ℝ) + 1) * ((m : ℝ) + 2))⁻¹ = x →
      (c : ℝ) ^ x = ((c ^ k : ℕ) : ℝ) ^ (((m : ℝ) + 1) * ((m : ℝ) + 2))⁻¹ := by
    rintro c k _ rfl
    rw [Nat.cast_pow, Real.rpow_natCast_mul c.cast_nonneg]
  rw [e a (m + 1), e b (m + 2)]
  · exact Real.rpow_lt_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) (by positivity)
  all_goals push_cast; field_simp; try ring

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_R2.H1 := by
  intro n hn
  have hP : (Prime : ℕ → Prop) = Nat.Prime := funext fun p => propext Nat.prime_iff.symm
  have h5 : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by norm_num : Nat.Prime 13)
  unfold Firoozbakht.firoozbakhtSeq
  rw [hP]
  apply key
  interval_cases n <;> simp [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
    h5]
