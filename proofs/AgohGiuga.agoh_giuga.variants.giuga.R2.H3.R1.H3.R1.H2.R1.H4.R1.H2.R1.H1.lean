import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1

-- Step AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R1.H2.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R1.H2.R1.H4.R1.H2.R1
-- Credit: @Stewasev
-- H1 := ∀ n : ℕ, n ≤ 300 → n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →     n % 12 = 11 →     n.primeFactors.card % 8 = 5 → 10 ^ 2600000000 ≤ n.primeFactors.card →     (∀ p ∈ n.primeFactors, p % 12 = 11) →     (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →     (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →     (∃ k p q m D A L : ℕ,       12 ≤ k ∧ k % 8 = 4 ∧ (∑ r ∈ n.primeFactors, r) % 24 = (k + n) % 24 ∧       n.primeFactors.card % 3 = (2 * k + 1) % 3 ∧       ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧       p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧       (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧       m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧       L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧       A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧       m % 12 = 11 ∧ A % 24 = 1 ∧       16 ∣ m ^ 2 - A ∧ ((m % 8 = 7 ∧ A % 48 = 1) ∨ (m % 8 = 3 ∧ A % 48 = 25)) ∧       Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧       m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧       (A * p - m) * (A * q - m) = m ^ 2 - A ∧       q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧       2 * q < m ∧ 8 * p < 3 * A ^ 2 ∧ 8 * m < 3 * A ^ 3 ∧       32 * n < A ^ 8 ∧ 3 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧       2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧       (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)) ∧       10 ^ n.primeFactors.card < n ∧ 10 ^ L.primeFactors.card < L ∧       4 * ((k : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧       2000000000 ≤ L.primeFactors.card ∧       n.primeFactors.card - 2 ≤ L.divisors.card ∧ (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧       ¬ (5 ∣ L) ∧ (∀ r ∈ m.primeFactors, r % 5 ≠ 1) ∧ p * q < 2 * m * L ∧ (∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') → 2 * L ∣ m * (p' * q') - 1 → p' * q' < 2 * m * L → p' = p ∧ q' = q)) →     False

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n h1 _ _ hodd h3 h12 hcard
  have hn0 : 0 < n := by omega
  have hge5 : ∀ p ∈ n.primeFactors, 5 ≤ p := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, hm⟩ := hdvd
      omega
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact h3 hdvd
    have := hpr.two_le
    have hp4 : p ≠ 4 := by
      rintro rfl
      exact absurd hpr (by decide)
    omega
  have hprod_le : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)
  have hpow_le : 5 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    calc 5 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 5 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod' hge5
  have hc5 : 5 ≤ n.primeFactors.card := by omega
  have h55 : 5 ^ 5 ≤ 5 ^ n.primeFactors.card := Nat.pow_le_pow_right (by omega) hc5
  omega
