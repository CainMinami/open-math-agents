import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R4_H3_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R4_H3_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _ _ _ hodd hcard
  have hpos : 0 < n := by omega
  have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  have hle : (∏ p ∈ n.primeFactors, p) ≤ n := Nat.le_of_dvd hpos hdvd
  have hge3 : ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
    have := hpr.two_le
    omega
  have hge5 : ∀ p ∈ n.primeFactors.erase 3, 5 ≤ p := by
    intro p hp
    have hne3 : p ≠ 3 := Finset.ne_of_mem_erase hp
    have hmem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hmem
    have h3 : 3 ≤ p := hge3 p hmem
    have hne4 : p ≠ 4 := by rintro rfl; norm_num at hpr
    omega
  by_cases h3 : 3 ∈ n.primeFactors
  · have hmul := Finset.mul_prod_erase n.primeFactors (fun p => p) h3
    have hcard_er : 3 ≤ (n.primeFactors.erase 3).card := by
      rw [Finset.card_erase_of_mem h3]; omega
    have hprod_er : 5 ^ (n.primeFactors.erase 3).card ≤ ∏ p ∈ n.primeFactors.erase 3, p := by
      simpa using Finset.prod_le_prod' (s := n.primeFactors.erase 3) (f := fun _ => 5) (g := fun p => p) hge5
    have h53 : 5 ^ 3 ≤ 5 ^ (n.primeFactors.erase 3).card := Nat.pow_le_pow_right (by omega) hcard_er
    omega
  · have hge5_all : ∀ p ∈ n.primeFactors, 5 ≤ p := by
      intro p hp
      have hne3 : p ≠ 3 := by rintro rfl; exact h3 hp
      exact hge5 p (Finset.mem_erase.mpr ⟨hne3, hp⟩)
    have hprod : 5 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
      simpa using Finset.prod_le_prod' (s := n.primeFactors) (f := fun _ => 5) (g := fun p => p) hge5_all
    have h54 : 5 ^ 4 ≤ 5 ^ n.primeFactors.card := Nat.pow_le_pow_right (by omega) hcard
    omega
