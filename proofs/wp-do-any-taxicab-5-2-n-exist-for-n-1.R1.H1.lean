import OMAReductions.R_wp_do_any_taxicab_5_2_n_exist_for_n_1_R1

-- Step wp-do-any-taxicab-5-2-n-exist-for-n-1.R1.H1
-- Reduction by @kumagi. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Let p be a prime factor of n with p^a exactly dividing n. Then p^(a+1) divides p*n, so
-- z^2 ≡ n mod p^(a+1). Hence p^a divides z^2 but p^(a+1) does not, so the exponent of p in
-- z^2 is a. That exponent is twice the exponent of p in z, so a is even. With every exponent
-- even, n is the square of the product of p^(a/2), and Nat.sqrt recovers that product.

theorem OMA.solution : OMA.R_wp_do_any_taxicab_5_2_n_exist_for_n_1_R1.H1 := by
  intro n h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : n ≠ 0 := hn.ne'
  have heven : ∀ p, Even (n.factorization p) := by
    intro p
    by_cases hp : p ∈ n.primeFactors
    · have pp : p.Prime := Nat.prime_of_mem_primeFactors hp
      obtain ⟨z, -, hz⟩ := h p hp
      have hd1 : p ^ n.factorization p ∣ p * n := dvd_mul_of_dvd_right (Nat.ordProj_dvd n p) p
      have hd2 : p ^ (n.factorization p + 1) ∣ p * n := by
        rw [pow_succ']
        exact mul_dvd_mul_left p (Nat.ordProj_dvd n p)
      have hnd : ¬ p ^ (n.factorization p + 1) ∣ n := Nat.pow_succ_factorization_not_dvd hn0 pp
      have h1 : p ^ n.factorization p ∣ z ^ 2 := (hz.dvd_iff hd1).mpr (Nat.ordProj_dvd n p)
      have h2 : ¬ p ^ (n.factorization p + 1) ∣ z ^ 2 := fun h' => hnd ((hz.dvd_iff hd2).mp h')
      have hz0 : z ^ 2 ≠ 0 := fun h0 => h2 (h0 ▸ dvd_zero _)
      have e1 := (pp.pow_dvd_iff_le_factorization hz0).mp h1
      have e2 := mt (pp.pow_dvd_iff_le_factorization hz0).mpr h2
      have e3 : (z ^ 2).factorization p = 2 * z.factorization p := by
        simp [Nat.factorization_pow]
      refine ⟨z.factorization p, ?_⟩
      omega
    · have h0 : n.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hp
      rw [h0]
      exact ⟨0, rfl⟩
  have hm : (∏ p ∈ n.factorization.support, p ^ (n.factorization p / 2)) ^ 2 = n := by
    rw [← Finset.prod_pow]
    calc ∏ p ∈ n.factorization.support, (p ^ (n.factorization p / 2)) ^ 2
        = ∏ p ∈ n.factorization.support, p ^ (n.factorization p) := by
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp (heven p))]
      _ = n := Nat.prod_factorization_pow_eq_self hn0
  rw [← hm, Nat.sqrt_eq']
