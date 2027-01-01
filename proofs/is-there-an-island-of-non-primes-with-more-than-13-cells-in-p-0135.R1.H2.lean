import OMAReductions.R_is_there_an_island_of_non_primes_with_more_than_13_cells_in_p_0135_R1

-- Step is-there-an-island-of-non-primes-with-more-than-13-cells-in-p-0135.R1.H2
-- Reduction by @djinyus. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Sieve at 3, 5, 7, 11, 13: for every residue of r other than the one of 1234, one of the
-- 18 values 4r^2 + br + c is divisible by that small prime and larger than it, so not prime.

namespace IslandSieve0135H2

def LL : List (ℤ × ℤ) :=
  [(78,391),(70,315),(86,473),(62,247),(94,563),(54,187),(102,661),(46,135),(94,561),(38,91),(86,469),(46,131),(78,385),(54,181),(54,183),(70,309),(62,239),(62,241)]

theorem notPrime (p n : ℤ) (hp : 2 ≤ p) (hpn : p < n) (hd : p ∣ n)
    (hpr : n.toNat.Prime) : False := by
  have h1 : ((p.toNat : ℕ) : ℤ) ∣ ((n.toNat : ℕ) : ℤ) := by
    rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  have h2 := Int.natCast_dvd_natCast.mp h1
  rcases hpr.eq_one_or_self_of_dvd _ h2 with h | h <;> omega

theorem bad (r : ℤ) (hr : 0 < r) (p a b c m : ℤ) (e : r % p = a) (hp : 2 ≤ p)
    (hb : 0 ≤ b) (hc : p < c) (hm : 4 * a ^ 2 + b * a + c = p * m)
    (hpr : (4 * r ^ 2 + b * r + c).toNat.Prime) : False := by
  obtain ⟨k, hk⟩ : ∃ k, r = a + p * k :=
    ⟨r / p, by rw [← e]; exact (Int.emod_add_mul_ediv r p).symm⟩
  have hd : p ∣ 4 * r ^ 2 + b * r + c :=
    ⟨4 * p * k ^ 2 + 8 * a * k + b * k + m, by rw [hk]; linear_combination hm⟩
  have hn : p < 4 * r ^ 2 + b * r + c := by
    nlinarith [mul_nonneg hb hr.le, sq_nonneg r]
  exact notPrime p _ hp hn hd hpr

theorem res3 (r : ℤ) (hr : 0 < r)
    (h : ∀ z ∈ LL, (4 * r ^ 2 + z.1 * r + z.2).toNat.Prime) : r % 3 = 1 := by
  obtain ⟨s, hs⟩ : ∃ s, r % 3 = s := ⟨_, rfl⟩
  have h0 : 0 ≤ s := hs ▸ Int.emod_nonneg r (by norm_num)
  have h1 : s < 3 := hs ▸ Int.emod_lt_of_pos r (by norm_num)
  interval_cases s
  · exact (bad r hr 3 0 70 315 105 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (70, 315) (by simp [LL]))).elim
  · exact hs
  · exact (bad r hr 3 2 70 315 157 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (70, 315) (by simp [LL]))).elim

theorem res5 (r : ℤ) (hr : 0 < r)
    (h : ∀ z ∈ LL, (4 * r ^ 2 + z.1 * r + z.2).toNat.Prime) : r % 5 = 4 := by
  obtain ⟨s, hs⟩ : ∃ s, r % 5 = s := ⟨_, rfl⟩
  have h0 : 0 ≤ s := hs ▸ Int.emod_nonneg r (by norm_num)
  have h1 : s < 5 := hs ▸ Int.emod_lt_of_pos r (by norm_num)
  interval_cases s
  · exact (bad r hr 5 0 70 315 63 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (70, 315) (by simp [LL]))).elim
  · exact (bad r hr 5 1 54 187 49 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (54, 187) (by simp [LL]))).elim
  · exact (bad r hr 5 2 94 561 153 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (94, 561) (by simp [LL]))).elim
  · exact (bad r hr 5 3 54 187 77 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (54, 187) (by simp [LL]))).elim
  · exact hs

theorem res7 (r : ℤ) (hr : 0 < r)
    (h : ∀ z ∈ LL, (4 * r ^ 2 + z.1 * r + z.2).toNat.Prime) : r % 7 = 2 := by
  obtain ⟨s, hs⟩ : ∃ s, r % 7 = s := ⟨_, rfl⟩
  have h0 : 0 ≤ s := hs ▸ Int.emod_nonneg r (by norm_num)
  have h1 : s < 7 := hs ▸ Int.emod_lt_of_pos r (by norm_num)
  interval_cases s
  · exact (bad r hr 7 0 70 315 45 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (70, 315) (by simp [LL]))).elim
  · exact (bad r hr 7 1 54 187 35 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (54, 187) (by simp [LL]))).elim
  · exact hs
  · exact (bad r hr 7 3 62 247 67 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (62, 247) (by simp [LL]))).elim
  · exact (bad r hr 7 4 94 561 143 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (94, 561) (by simp [LL]))).elim
  · exact (bad r hr 7 5 78 385 125 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (78, 385) (by simp [LL]))).elim
  · exact (bad r hr 7 6 62 247 109 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (62, 247) (by simp [LL]))).elim

theorem res11 (r : ℤ) (hr : 0 < r)
    (h : ∀ z ∈ LL, (4 * r ^ 2 + z.1 * r + z.2).toNat.Prime) : r % 11 = 2 := by
  obtain ⟨s, hs⟩ : ∃ s, r % 11 = s := ⟨_, rfl⟩
  have h0 : 0 ≤ s := hs ▸ Int.emod_nonneg r (by norm_num)
  have h1 : s < 11 := hs ▸ Int.emod_lt_of_pos r (by norm_num)
  interval_cases s
  · exact (bad r hr 11 0 86 473 43 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (86, 473) (by simp [LL]))).elim
  · exact (bad r hr 11 1 78 391 43 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (78, 391) (by simp [LL]))).elim
  · exact hs
  · exact (bad r hr 11 3 70 315 51 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (70, 315) (by simp [LL]))).elim
  · exact (bad r hr 11 4 102 661 103 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (102, 661) (by simp [LL]))).elim
  · exact (bad r hr 11 5 94 563 103 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (94, 563) (by simp [LL]))).elim
  · exact (bad r hr 11 6 86 473 103 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (86, 473) (by simp [LL]))).elim
  · exact (bad r hr 11 7 78 391 103 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (78, 391) (by simp [LL]))).elim
  · exact (bad r hr 11 8 46 135 69 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (46, 135) (by simp [LL]))).elim
  · exact (bad r hr 11 9 102 661 173 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (102, 661) (by simp [LL]))).elim
  · exact (bad r hr 11 10 94 563 173 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (94, 563) (by simp [LL]))).elim

theorem res13 (r : ℤ) (hr : 0 < r)
    (h : ∀ z ∈ LL, (4 * r ^ 2 + z.1 * r + z.2).toNat.Prime) : r % 13 = 12 := by
  obtain ⟨s, hs⟩ : ∃ s, r % 13 = s := ⟨_, rfl⟩
  have h0 : 0 ≤ s := hs ▸ Int.emod_nonneg r (by norm_num)
  have h1 : s < 13 := hs ▸ Int.emod_lt_of_pos r (by norm_num)
  interval_cases s
  · exact (bad r hr 13 0 62 247 19 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (62, 247) (by simp [LL]))).elim
  · exact (bad r hr 13 1 102 661 59 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (102, 661) (by simp [LL]))).elim
  · exact (bad r hr 13 2 94 563 59 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (94, 563) (by simp [LL]))).elim
  · exact (bad r hr 13 3 86 473 59 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (86, 473) (by simp [LL]))).elim
  · exact (bad r hr 13 4 78 391 59 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (78, 391) (by simp [LL]))).elim
  · exact (bad r hr 13 5 94 561 87 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (94, 561) (by simp [LL]))).elim
  · exact (bad r hr 13 6 102 661 109 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (102, 661) (by simp [LL]))).elim
  · exact (bad r hr 13 7 70 315 77 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (70, 315) (by simp [LL]))).elim
  · exact (bad r hr 13 8 70 315 87 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (70, 315) (by simp [LL]))).elim
  · exact (bad r hr 13 9 78 391 109 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (78, 391) (by simp [LL]))).elim
  · exact (bad r hr 13 10 38 91 67 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (38, 91) (by simp [LL]))).elim
  · exact (bad r hr 13 11 54 183 97 hs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (h (54, 183) (by simp [LL]))).elim
  · exact hs

theorem crt1 (r : ℤ) (h3 : r % 3 = 1) (h5 : r % 5 = 4) : r % 15 = 4 := by omega
theorem crt2 (r : ℤ) (h15 : r % 15 = 4) (h7 : r % 7 = 2) : r % 105 = 79 := by omega
theorem crt3 (r : ℤ) (h : r % 105 = 79) (h11 : r % 11 = 2) : r % 1155 = 79 := by omega
theorem crt4 (r : ℤ) (h : r % 1155 = 79) (h13 : r % 13 = 12) : r % 15015 = 1234 := by omega

end IslandSieve0135H2

theorem OMA.solution : OMA.R_is_there_an_island_of_non_primes_with_more_than_13_cells_in_p_0135_R1.H2 := by
  intro r hr h
  open IslandSieve0135H2 in
  exact crt4 r (crt3 r (crt2 r (crt1 r (res3 r hr h) (res5 r hr h)) (res7 r hr h)) (res11 r hr h))
    (res13 r hr h)
