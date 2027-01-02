import OMAReductions.R_OeisA17666_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_OeisA17666_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k _ hhi _ hodd _ _ hcard
  exfalso
  have hn : 0 < n := by omega
  have hprod : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have h3 : ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hne : p ≠ 2 := by
      intro h2
      have hd : 2 ∣ n := by
        have hm : 2 ∈ n.primeFactors := by simpa [h2] using hp
        exact Nat.dvd_of_mem_primeFactorsList
          (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hm)
      exact hodd.not_two_dvd_nat hd
    have : 2 ≤ p := hpprime.two_le
    omega
  have hpow : 3 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    calc
      3 ^ n.primeFactors.card = ∏ p ∈ n.primeFactors, (3 : ℕ) := by
        simp [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod' fun p hp => h3 p hp
  have h8 : 8 ≤ n.primeFactors.card := by omega
  have hle : (3 : ℕ) ^ 8 ≤ 3 ^ n.primeFactors.card :=
    Nat.pow_le_pow_right (by decide) h8
  have hgt : 2400 < (3 : ℕ) ^ 8 := by decide
  have hlt : 2400 < n := by
    calc
      2400 < (3 : ℕ) ^ 8 := hgt
      _ ≤ 3 ^ n.primeFactors.card := hle
      _ ≤ ∏ p ∈ n.primeFactors, p := hpow
      _ ≤ n := hprod
  exact not_le_of_gt hlt hhi
