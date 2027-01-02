import OMAReductions.R_oeis_a338790_R1_H2_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a338790_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 :=
  by
    intro n hlo hhi _ _ hcard
    have hpos : 0 < n := by omega
    have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
    have hle : (∏ p ∈ n.primeFactors, p) ≤ n := Nat.le_of_dvd hpos hdvd
    have hge2 : ∀ p ∈ n.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have hge3 : ∀ p ∈ n.primeFactors.erase 2, 3 ≤ p := by
      intro p hp
      have := hge2 p (Finset.mem_of_mem_erase hp)
      have := Finset.ne_of_mem_erase hp
      omega
    have hge5 : ∀ p ∈ (n.primeFactors.erase 2).erase 3, 5 ≤ p := by
      intro p hp
      have hne3 : p ≠ 3 := Finset.ne_of_mem_erase hp
      have hmem2 : p ∈ n.primeFactors.erase 2 := Finset.mem_of_mem_erase hp
      have h3 : 3 ≤ p := hge3 p hmem2
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hmem2)
      have hne4 : p ≠ 4 := by rintro rfl; norm_num at hpr
      omega
    have hcard_er : 3 ≤ ((n.primeFactors.erase 2).erase 3).card := by
      have h1 : n.primeFactors.card - 1 ≤ (n.primeFactors.erase 2).card := by
        by_cases h2 : 2 ∈ n.primeFactors
        · rw [Finset.card_erase_of_mem h2]
        · rw [Finset.erase_eq_of_notMem h2]; omega
      have h2 : (n.primeFactors.erase 2).card - 1 ≤ ((n.primeFactors.erase 2).erase 3).card := by
        by_cases h3 : 3 ∈ n.primeFactors.erase 2
        · rw [Finset.card_erase_of_mem h3]
        · rw [Finset.erase_eq_of_notMem h3]; omega
      omega
    have hsub : ((n.primeFactors.erase 2).erase 3) ⊆ n.primeFactors :=
      (Finset.erase_subset 3 _).trans (Finset.erase_subset 2 _)
    have hprod_sub : (∏ p ∈ (n.primeFactors.erase 2).erase 3, p) ≤ ∏ p ∈ n.primeFactors, p := by
      have hpos_all : ∀ p ∈ n.primeFactors, 1 ≤ p := fun p hp => by have := hge2 p hp; omega
      exact Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => hpos_all p hp)
    have hprod_er : 5 ^ ((n.primeFactors.erase 2).erase 3).card ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, p := by
      simpa using Finset.prod_le_prod' (s := (n.primeFactors.erase 2).erase 3) (f := fun _ => 5) (g := fun p => p) hge5
    have h53 : 5 ^ 3 ≤ 5 ^ ((n.primeFactors.erase 2).erase 3).card := Nat.pow_le_pow_right (by omega) hcard_er
    by_cases h2 : 2 ∈ n.primeFactors
    · by_cases h3 : 3 ∈ n.primeFactors.erase 2
      · have hm1 := Finset.mul_prod_erase n.primeFactors (fun p => p) h2
        have hm2 := Finset.mul_prod_erase (n.primeFactors.erase 2) (fun p => p) h3
        omega
      · have hcard2 : 4 ≤ ((n.primeFactors.erase 2).erase 3).card := by
          rw [Finset.erase_eq_of_notMem h3, Finset.card_erase_of_mem h2]; omega
        have h54 : 5 ^ 4 ≤ 5 ^ ((n.primeFactors.erase 2).erase 3).card := Nat.pow_le_pow_right (by omega) hcard2
        omega
    · have hcard2 : 4 ≤ ((n.primeFactors.erase 2).erase 3).card := by
        rw [Finset.erase_eq_of_notMem h2]
        by_cases h3 : 3 ∈ n.primeFactors
        · rw [Finset.card_erase_of_mem h3]; omega
        · rw [Finset.erase_eq_of_notMem h3]; omega
      have h54 : 5 ^ 4 ≤ 5 ^ ((n.primeFactors.erase 2).erase 3).card := Nat.pow_le_pow_right (by omega) hcard2
      omega
