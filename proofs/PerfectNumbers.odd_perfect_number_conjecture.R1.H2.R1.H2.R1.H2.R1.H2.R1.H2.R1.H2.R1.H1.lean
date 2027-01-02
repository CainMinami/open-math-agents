import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hn _ _ _ hcard _
  have hpos : 0 < n := by omega
  have hdvd : ∏ p ∈ n.primeFactors, p ∣ n := Nat.prod_primeFactors_dvd n
  have hle : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hpos hdvd
  have htwo : ∀ p ∈ n.primeFactors, (2 : ℕ) ≤ p := by
    intro p hp
    exact Nat.Prime.two_le (Nat.mem_primeFactors.mp hp).1
  have hconst : 2 ^ 15 ≤ ∏ p ∈ n.primeFactors, p := by
    have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ n.primeFactors.card :=
      pow_le_pow_right' (by decide : (1 : ℕ) ≤ 2) hcard
    have heq : 2 ^ n.primeFactors.card = ∏ p ∈ n.primeFactors, (2 : ℕ) :=
      (Finset.prod_const (s := n.primeFactors) (2 : ℕ)).symm
    have hprod : ∏ p ∈ n.primeFactors, (2 : ℕ) ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) htwo
    calc
      (2 : ℕ) ^ 15 ≤ 2 ^ n.primeFactors.card := hpow
      _ = ∏ p ∈ n.primeFactors, (2 : ℕ) := heq
      _ ≤ ∏ p ∈ n.primeFactors, p := hprod
  have hbig : 32768 ≤ n := by
    have hnum : (2 : ℕ) ^ 15 = 32768 := by norm_num
    rw [hnum] at hconst
    exact le_trans hconst hle
  omega
