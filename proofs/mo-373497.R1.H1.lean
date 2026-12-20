import OMAReductions.R_mo_373497_R1

theorem OMA.solution : OMA.R_mo_373497_R1.H1 := by
  intro a m ha hm ham hd hnp hc
  rw [Nat.support_factorization, ← isPrimePow_iff_card_primeFactors_eq_one,
    isPrimePow_nat_iff] at hc
  obtain ⟨q, k, hq, hk, h⟩ := hc
  rw [← h] at hd hnp
  have hk2 : 2 ≤ k := by
    by_contra hlt
    obtain rfl : k = 1 := by omega
    exact hnp (by simpa using hq)
  rw [Nat.totient_prime_pow hq hk] at hd
  have := Nat.le_of_dvd (by have := hq.two_le; omega) ((Nat.Coprime.pow_right _
    (hq.coprime_iff_not_dvd.2 fun hqm => hq.one_lt.ne' (Nat.dvd_one.1
      ((Nat.dvd_add_right (hqm.mul_left a)).1 (h ▸ dvd_pow_self q hk.ne')))).symm).dvd_of_dvd_mul_left hd)
  have := Nat.minFac_le (by omega : 0 < m)
  have := Nat.pow_le_pow_right hq.pos hk2
  nlinarith [mul_le_mul' (show a + 2 ≤ q by omega) (show m + 1 ≤ q by omega)]
