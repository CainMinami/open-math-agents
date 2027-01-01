import OMAReductions.R_oeis_a215699_c2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a215699_c2

private lemma test_sq (x : ℕ) (hx : 1 < x) :
    (1 + x ^ 2).Prime ↔ ∀ p : ℕ, p.Prime → p ≤ x → ¬ p ∣ 1 + x ^ 2 := by
  constructor
  · intro h p hp hpx hd
    have he := ((Nat.dvd_prime h).mp hd).resolve_left hp.ne_one
    nlinarith
  · intro h
    by_contra hf
    have hsq := Nat.minFac_sq_le_self (show 0 < 1 + x ^ 2 by omega) hf
    have hmin : (1 + x ^ 2).minFac ≤ x := by
      by_contra! hgt
      nlinarith [Nat.pow_le_pow_left hgt 2]
    exact h _ (Nat.minFac_prime (by nlinarith)) hmin (Nat.minFac_dvd _)

lemma square_test (b : ℕ) (hb : 1 < b) :
    (1 + b ^ 512).Prime ↔ ∀ p : ℕ, p.Prime → p ≤ b ^ 256 → ¬ p ∣ 1 + b ^ 512 := by
  have h := test_sq (b ^ 256) (one_lt_pow₀ hb (by decide))
  rw [← pow_mul, show (256 : ℕ) * 2 = 512 by decide] at h
  exact h

theorem OMA.solution : OMA.R_oeis_a215699_c2_R1_H1_R1.H1 := square_test
