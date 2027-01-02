import OMAReductions.R_mse_4644698_R2

-- Credit: @charlesbreeze
-- Source: https://math.stackexchange.com/questions/4644698 and @thatoneguy006's R2.
-- Any composite factor at most x would have a prime divisor in the factorial.
theorem OMA.solution : OMA.R_mse_4644698_R2.H1 := by
  intro x a lo hi sieve
  have hpos : 1 ≤ x.sqrt := Nat.le_sqrt.mpr (by omega)
  have prime (m : ℕ) (hm : 1 < m) (mx : m ≤ x) (hd : m ∣ (a-1)*(a+1)) : m.Prime := by
    by_contra hc
    have hp := Nat.minFac_prime (n := m) (by omega)
    have hs := Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hc).trans mx)
    have hf := Nat.dvd_factorial hp.pos hs
    have hg := Nat.dvd_gcd hf ((Nat.minFac_dvd m).trans hd)
    rw [sieve.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  exact ⟨prime (a-1) (by omega) (by omega) (Nat.dvd_mul_right _ _),
    prime (a+1) (by omega) (by omega) (Nat.dvd_mul_left _ _)⟩
