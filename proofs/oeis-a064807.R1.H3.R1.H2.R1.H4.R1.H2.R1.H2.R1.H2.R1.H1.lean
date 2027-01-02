import OMAReductions.R_oeis_a064807_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a064807.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a064807.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n k : ℕ, 1200 < n → n ≤ 2400 → n % 9 = 7 → ¬7 ∣ n → 2 ∣ n → ArithmeticFunction.sigma 1 n = k*n →     3 ≤ k → (¬9 ∣ k → ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p)) →     6 ≤ n.primeFactors.card →     (4 ≤ k → 12 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 43 ≤ p) ∧ 622988634841430 ≤ n) →     (5 ≤ k → 29 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 127 ≤ p) ∧ 10^47 ≤ n) →     (6 ≤ k → 68 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 349 ≤ p) ∧ 10^139 ≤ n) → False

theorem OMA.solution : OMA.R_oeis_a064807_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k hlo hhi hmod _ heven _ _ _ hcard _ _ _
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, by omega⟩
  have hc : 5 ≤ (n.primeFactors.erase 2).card := by
    rw [Finset.card_erase_of_mem htwo]
    omega
  -- 9で割った余りが7なので、2以外の素因数はすべて5以上になる。
  have hlarge : ∀ p ∈ n.primeFactors.erase 2, 5 ≤ p := by
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hmem
    have hl := hprime.two_le
    by_contra! hu
    interval_cases p
    · exact hne rfl
    · omega
    · exact (by decide : ¬ Nat.Prime 4) hprime
  have hbound : 5 ^ 5 ≤ n := by
    calc
      5 ^ 5 ≤ 5 ^ (n.primeFactors.erase 2).card :=
        Nat.pow_le_pow_right (by decide) hc
      _ = ∏ _p ∈ n.primeFactors.erase 2, 5 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors.erase 2, p :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hlarge
      _ ≤ n := Nat.le_of_dvd (by omega)
        ((Finset.prod_dvd_prod_of_subset _ n.primeFactors (fun p => p)
          (Finset.erase_subset 2 n.primeFactors)).trans (Nat.prod_primeFactors_dvd n))
  exact (by decide : ¬ (5 : ℕ) ^ 5 ≤ 2400) (hbound.trans hhi)
