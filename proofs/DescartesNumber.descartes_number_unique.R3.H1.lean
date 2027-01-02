import OMAReductions.R_DescartesNumber_descartes_number_unique_R3
import Mathlib

/-
Proof of `DescartesNumber.descartes_number_unique.R3.H1`: no Descartes factorization `(m, w)`
can have `m` supported on at most two distinct primes (`m.primeFactors.card ≤ 2`).
-/

open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_DescartesNumber_descartes_number_unique_R3.H1 := by
  intro m w hf _hsq hw4 hw9 hab hcard
  rcases hf with ⟨hw_comp, hodd, hcop, heq⟩
  have hodd_m : Odd m := (Nat.odd_mul.mp hodd).1
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hodd_m
  have hm_gt1 : 1 < m := by
    by_contra hle
    have hm1 : m = 1 := by omega
    subst hm1
    simp at heq
    have := hw_comp.1
    omega
  have hprod := OMA.R_DescartesNumber_descartes_number_unique_R3.sigma_mul_prod_sub_one_lt hm_gt1
  have hne : m.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hm_pos.ne'⟩⟩
  have hcard_pos : 1 ≤ m.primeFactors.card := Finset.card_pos.mpr hne
  have hcases : m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 := by omega
  rcases hcases with hc1 | hc2
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    have hp_mem : p ∈ m.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    have hp3 : 3 ≤ p := by
      have hp2 : p ≠ 2 := by
        intro h2
        subst h2
        rcases hp_dvd with ⟨c, hc⟩
        rcases hodd_m with ⟨u, hu⟩
        omega
      have := hp_prime.two_le
      omega
    rw [hp_eq, Finset.prod_singleton, Finset.prod_singleton] at hprod
    have h1 : 9 * m * (p - 1) ≤ 5 * σ 1 m * (p - 1) := Nat.mul_le_mul_right (p - 1) hab
    have h2 : 5 * (σ 1 m * (p - 1)) < 5 * (m * p) := Nat.mul_lt_mul_of_pos_left hprod (by decide)
    have h3 : 9 * (p - 1) < 5 * p := by nlinarith
    omega
  · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hc2
    wlog hlt : p < q generalizing p q
    · exact this q p hpq.symm (by rw [Finset.pair_comm]; exact hpq_eq) (by omega)
    have hp_mem : p ∈ m.primeFactors := by rw [hpq_eq]; simp
    have hq_mem : q ∈ m.primeFactors := by rw [hpq_eq]; simp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    have hp3 : 3 ≤ p := by
      have hp2 : p ≠ 2 := by
        intro h2
        subst h2
        rcases hp_dvd with ⟨c, hc⟩
        rcases hodd_m with ⟨u, hu⟩
        omega
      have := hp_prime.two_le
      omega
    rw [hpq_eq, Finset.prod_pair hpq, Finset.prod_pair hpq] at hprod
    by_cases hp5 : 5 ≤ p
    · have hq7 : 7 ≤ q := by
        have hq6 : q ≠ 6 := by intro h6; subst h6; exact absurd hq_prime (by decide)
        omega
      have h1 : 9 * m * ((p - 1) * (q - 1)) ≤ 5 * σ 1 m * ((p - 1) * (q - 1)) :=
        Nat.mul_le_mul_right _ hab
      have h2 : 5 * (σ 1 m * ((p - 1) * (q - 1))) < 5 * (m * (p * q)) :=
        Nat.mul_lt_mul_of_pos_left hprod (by decide)
      have h3 : 9 * ((p - 1) * (q - 1)) < 5 * (p * q) := by nlinarith
      have hp1 : 1 ≤ p := by omega
      have hq1 : 1 ≤ q := by omega
      zify [hp1, hq1] at h3
      nlinarith
    · have hp_eq3 : p = 3 := by
        have hp4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp_prime (by decide)
        omega
      subst hp_eq3
      by_cases hq7 : 7 ≤ q
      · have h1 : 9 * m * (2 * (q - 1)) ≤ 5 * σ 1 m * (2 * (q - 1)) :=
          Nat.mul_le_mul_right _ hab
        have h2 : 5 * (σ 1 m * (2 * (q - 1))) < 5 * (m * (3 * q)) :=
          Nat.mul_lt_mul_of_pos_left hprod (by decide)
        have h3 : 9 * (2 * (q - 1)) < 5 * (3 * q) := by nlinarith
        omega
      · have hq_eq5 : q = 5 := by
          have hq4 : q ≠ 4 := by intro h4; subst h4; exact absurd hq_prime (by decide)
          have hq6 : q ≠ 6 := by intro h6; subst h6; exact absurd hq_prime (by decide)
          omega
        subst hq_eq5
        have h8 : 8 * σ 1 m < 15 * m := by linarith
        have hw15 : w < 15 := by
          have h1 : 8 * (σ 1 m * (w + 1)) < 15 * m * (w + 1) := by nlinarith
          rw [heq] at h1
          nlinarith
        have hw_cases : w = 9 ∨ w = 13 := by omega
        rcases hw_cases with rfl | rfl
        · have h3w : 3 ∣ 9 := by decide
          have h3g : 3 ∣ Nat.gcd m 9 := Nat.dvd_gcd hp_dvd h3w
          rw [hcop.gcd_eq_one] at h3g
          omega
        · exact hw_comp.2 (by decide)
