import OMAReductions.R_Superperfect_twoFivePerfect_R4
import Mathlib

/-
Proof of `Superperfect.twoFivePerfect.R4.H2`: no integer `n` with `σ 1 n = 2 ^ a`
is `(2, 5)`-perfect. Indeed `σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 = 5 * n` forces `5 / 2 < σ 1 n / n`,
while `σ 1 n = 2 ^ a` forces `n` to be a product of distinct Mersenne primes, giving
`σ 1 n / n < (4 / 3) * (7 / 5) = 28 / 15 < 5 / 2`.
-/

open scoped ArithmeticFunction.sigma
open OMA.R_Superperfect_twoFivePerfect_R4

theorem OMA.solution : OMA.R_Superperfect_twoFivePerfect_R4.H2 := by
  intro n a hma ⟨hn_pos, heq⟩
  have hsig_eq : σ 1 (σ 1 n) = 5 * n := by
    simpa [Function.iterate_succ_apply'] using heq
  rw [hma] at hsig_eq
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0
    norm_num at hsig_eq
    omega
  have h2a_sig : σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow Nat.prime_two]
    simp only [mul_one]
    have hg := geom_sum_mul_sub_one 2 (a + 1) (by decide)
    omega
  rw [h2a_sig] at hsig_eq
  have hratio_gt : (5 / 2 : ℚ) < (σ 1 n : ℚ) / (n : ℚ) := by
    rw [hma]
    have hn_q_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hn_q_pos]
    have h5n_lt : 5 * n < 2 * 2 ^ a := by rw [← hsig_eq, pow_succ']; omega
    have h5n_q : (5 : ℚ) * (n : ℚ) < 2 * (2 ^ a : ℚ) := by exact_mod_cast h5n_lt
    push_cast
    linarith
  have hn_odd : Odd n := by
    by_contra hnot
    have h2n : 2 ∣ n := (Nat.not_odd_iff_even.mp hnot).two_dvd
    let b : ℕ := n.factorization 2
    have hb1 : 1 ≤ b := (Nat.prime_two.dvd_iff_one_le_factorization hn_pos.ne').mp h2n
    have hdvd : σ 1 (2 ^ b) ∣ σ 1 n := by
      rw [sigma_eq_prod_primeFactors hn_pos.ne']
      exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn_pos.ne'⟩)
    rw [hma] at hdvd
    have h2b_val : σ 1 (2 ^ b) = 2 ^ (b + 1) - 1 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow Nat.prime_two]
      simp only [mul_one]
      have hg := geom_sum_mul_sub_one 2 (b + 1) (by decide)
      omega
    rw [h2b_val] at hdvd
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hge3 : 3 ≤ 2 ^ (b + 1) - 1 := by
      have : 4 ≤ 2 ^ (b + 1) := (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have ht1 : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, pow_zero] at ht
      omega
    have hev : (2 ^ t) % 2 = 0 := by
      have : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
      omega
    have hodd_lhs : (2 ^ (b + 1) - 1) % 2 = 1 := by
      have h2b : 2 ∣ 2 ^ (b + 1) := dvd_pow_self 2 (by omega)
      rcases h2b with ⟨c, hc⟩
      have : 1 ≤ c := by omega
      omega
    rw [ht] at hodd_lhs
    omega
  have hprod_eq : (σ 1 n : ℚ) / (n : ℚ) =
      ∏ q ∈ n.primeFactors, (σ 1 (q ^ (n.factorization q)) : ℚ) / (q ^ (n.factorization q) : ℚ) := by
    have hfac : (∏ q ∈ n.primeFactors, q ^ (n.factorization q)) = n :=
      Nat.prod_factorization_pow_eq_self hn_pos.ne'
    rw [sigma_eq_prod_primeFactors hn_pos.ne']
    conv_lhs =>
      rhs
      rw [← hfac]
    push_cast
    rw [Finset.prod_div_distrib]
  have hq_odd : ∀ q ∈ n.primeFactors, Odd q := by
    intro q hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    rcases hn_odd with ⟨u, hu⟩
    by_contra hnp
    have h2n : 2 ∣ n := dvd_trans (Nat.not_odd_iff_even.mp hnp).two_dvd hqd
    rcases h2n with ⟨w, hw⟩
    omega
  have hmersenne : ∀ q ∈ n.primeFactors,
      ∃ r : ℕ, 2 ≤ r ∧ q = 2 ^ r - 1 ∧ σ 1 (q ^ (n.factorization q)) = 2 ^ r := by
    intro q hq
    have hdvd : σ 1 (q ^ (n.factorization q)) ∣ 2 ^ a := by
      rw [← hma, sigma_eq_prod_primeFactors hn_pos.ne']
      exact Finset.dvd_prod_of_mem _ hq
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have he1 : 1 ≤ n.factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hq))
    have ⟨_, hr2, hqr⟩ := mersenne_of_sigma_prime_pow_eq_two_pow
      (Nat.prime_of_mem_primeFactors hq) (hq_odd q hq) he1 hr
    exact ⟨r, hr2, hqr, hr⟩
  let S3 := n.primeFactors.erase 3
  have hbound_S3 :
      ∏ q ∈ S3, (σ 1 (q ^ (n.factorization q)) : ℚ) / (q ^ (n.factorization q) : ℚ) < 7 / 5 := by
    let f : ℕ → ℕ := fun q => Nat.log 2 (q + 1)
    have hf_eq : ∀ q ∈ S3, 3 ≤ f q ∧ q = 2 ^ (f q) - 1 ∧
        (σ 1 (q ^ (n.factorization q)) : ℚ) / (q ^ (n.factorization q) : ℚ) =
          (2 ^ (f q) : ℚ) / ((2 ^ (f q) : ℚ) - 1) := by
      intro q hq
      have hq3 : q ≠ 3 := (Finset.mem_erase.mp hq).1
      have hqm : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
      obtain ⟨r, hr2, hqr, hsr⟩ := hmersenne q hqm
      have hr3 : 3 ≤ r := by
        by_contra hlt
        have hr_eq2 : r = 2 := by omega
        rw [hr_eq2] at hqr
        omega
      have he1 : n.factorization q = 1 :=
        (mersenne_of_sigma_prime_pow_eq_two_pow (Nat.prime_of_mem_primeFactors hqm)
          (hq_odd q hqm)
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hqm)))
          hsr).1
      have hfr : f q = r := by
        dsimp [f]
        have h1 : q + 1 = 2 ^ r := by
          have : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
          omega
        rw [h1, Nat.log_pow (by decide)]
      rw [hfr]
      refine ⟨hr3, hqr, ?_⟩
      rw [hsr, he1, pow_one, hqr]
      have h1le : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
      simp [Nat.cast_sub h1le]
    have hf_inj : Set.InjOn f S3 := by
      intro q1 h1 q2 h2 heq_f
      rw [(hf_eq q1 h1).2.1, (hf_eq q2 h2).2.1, heq_f]
    have hprod_S3 :
        ∏ q ∈ S3, (σ 1 (q ^ (n.factorization q)) : ℚ) / (q ^ (n.factorization q) : ℚ) =
        ∏ r ∈ S3.image f, ((2 ^ r : ℚ) / ((2 ^ r : ℚ) - 1)) := by
      rw [Finset.prod_image (fun a ha b hb hab => hf_inj ha hb hab)]
      refine Finset.prod_congr rfl fun q hq => (hf_eq q hq).2.2
    rw [hprod_S3]
    exact mersenne_prod_bound fun r hr => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
      exact (hf_eq q hq).1
  have htotal_lt : (σ 1 n : ℚ) / (n : ℚ) < 5 / 2 := by
    rw [hprod_eq]
    by_cases h3_in : 3 ∈ n.primeFactors
    · rw [← Finset.mul_prod_erase _ _ h3_in]
      have h3_val : (σ 1 (3 ^ (n.factorization 3)) : ℚ) / ((3 : ℕ) : ℚ) ^ (n.factorization 3) = 4 / 3 := by
        obtain ⟨r, hr2, hqr, hsr⟩ := hmersenne 3 h3_in
        have hr_eq2 : r = 2 := by
          by_contra hne
          have : 8 ≤ 2 ^ r := (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
          omega
        subst hr_eq2
        have he1 : n.factorization 3 = 1 :=
          (mersenne_of_sigma_prime_pow_eq_two_pow (by decide) (by decide)
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ h3_in)))
            hsr).1
        rw [hsr, he1]
        norm_num
      rw [h3_val]
      linarith
    · have hS3_eq : n.primeFactors = S3 := (Finset.erase_eq_of_notMem h3_in).symm
      rw [hS3_eq]
      linarith
  linarith
