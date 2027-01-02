import OMAReductions.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Credit: @sashaMSU

/-- Even before the power-sum tests, a composite surviving the
prime-divisor restrictions is at least 37 * 71. -/
private theorem lower_bound {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (h : ∀ p : ℕ, p.Prime → p ∣ n →
      59 ≤ p ∨ (p = 37 ∧ (n - 3) % 36 = 32)) : 2627 ≤ n := by
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hc
  have hd := Nat.minFac_dvd n
  rcases h _ (Nat.minFac_prime hn.ne') hd with hp | ⟨hp, hr⟩
  · exact le_trans (by decide : 2627 ≤ 59 ^ 2) ((Nat.pow_le_pow_left hp 2).trans hs)
  rw [hp] at hd hs
  obtain ⟨q, hq⟩ := hd
  -- q ≥ 37 and q ≡ n ≡ 35 mod 36.
  have he : n - 3 = 36 * q + (q - 3) := by omega
  rw [he, Nat.mul_add_mod] at hr
  omega

theorem OMA.solution : OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hn hi _ hc _ _ h
  have hlo := lower_bound (by omega : 1 < n) hc (fun p hp hd => (h p hp hd).1)
  omega

