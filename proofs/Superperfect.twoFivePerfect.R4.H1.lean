import OMAReductions.R_Superperfect_twoFivePerfect_R4
import Mathlib

/-
Proof of `Superperfect.twoFivePerfect.R4.H1`: no power of two `n = 2 ^ a` is `(2, 5)`-perfect.
For `m = σ 1 (2 ^ a) = 2 ^ (a + 1) - 1`, `σ 1 m = 5 * 2 ^ a` forces `5 / 2 < σ 1 m / m`,
whereas at most one prime power `q ^ e ‖ m` has `5 ∣ σ 1 (q ^ e)` and every other prime factor
of `m` is a distinct Mersenne prime `2 ^ r - 1`, bounding `σ 1 m / m < (5 / 3) * (7 / 5) = 7 / 3`.
-/

open scoped ArithmeticFunction.sigma
open OMA.R_Superperfect_twoFivePerfect_R4

theorem OMA.solution : OMA.R_Superperfect_twoFivePerfect_R4.H1 := by
  intro a ⟨_, heq⟩
  have hsig_eq : σ 1 (σ 1 (2 ^ a)) = 5 * 2 ^ a := by
    simpa [Function.iterate_succ_apply'] using heq
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0
    norm_num at hsig_eq
  have hm_val : σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow Nat.prime_two]
    simp only [mul_one]
    have hg := geom_sum_mul_sub_one 2 (a + 1) (by decide)
    omega
  let m : ℕ := 2 ^ (a + 1) - 1
  have hsm : σ 1 m = 5 * 2 ^ a := by dsimp [m]; rw [← hm_val]; exact hsig_eq
  have hm_pos : 0 < m := by
    have : 4 ≤ 2 ^ (a + 1) := (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hm_odd : Odd m := by
    have h2 : 2 ∣ 2 ^ (a + 1) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨c, hc⟩
    have hc1 : 1 ≤ c := by omega
    refine ⟨c - 1, ?_⟩
    dsimp [m]
    omega
  have hratio_gt : (5 / 2 : ℚ) < (σ 1 m : ℚ) / (m : ℚ) := by
    rw [hsm]
    have hm_q_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hm_q_pos]
    have hm_lt : (m : ℚ) < 2 * (2 ^ a : ℚ) := by
      have : m < 2 * 2 ^ a := by dsimp [m]; rw [pow_succ']; omega
      exact_mod_cast this
    push_cast
    linarith
  have hprod_eq : (σ 1 m : ℚ) / (m : ℚ) =
      ∏ q ∈ m.primeFactors, (σ 1 (q ^ (m.factorization q)) : ℚ) / (q ^ (m.factorization q) : ℚ) := by
    have hfac : (∏ q ∈ m.primeFactors, q ^ (m.factorization q)) = m :=
      Nat.prod_factorization_pow_eq_self hm_pos.ne'
    rw [sigma_eq_prod_primeFactors hm_pos.ne']
    conv_lhs =>
      rhs
      rw [← hfac]
    push_cast
    rw [Finset.prod_div_distrib]
  have hfactor_dvd : ∀ q ∈ m.primeFactors, σ 1 (q ^ (m.factorization q)) ∣ 5 * 2 ^ a := by
    intro q hq
    rw [← hsm, sigma_eq_prod_primeFactors hm_pos.ne']
    exact Finset.dvd_prod_of_mem _ hq
  have hq_odd : ∀ q ∈ m.primeFactors, Odd q := by
    intro q hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    rcases hm_odd with ⟨u, hu⟩
    by_contra hnp
    have h2m : 2 ∣ m := dvd_trans (Nat.not_odd_iff_even.mp hnp).two_dvd hqd
    rcases h2m with ⟨w, hw⟩
    omega
  have h5_unique : ∀ q1 ∈ m.primeFactors, ∀ q2 ∈ m.primeFactors,
      5 ∣ σ 1 (q1 ^ (m.factorization q1)) → 5 ∣ σ 1 (q2 ^ (m.factorization q2)) → q1 = q2 := by
    intro q1 hq1 q2 hq2 h51 h52
    by_contra hne
    have hsub : ({q1, q2} : Finset ℕ) ⊆ m.primeFactors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hprod_dvd : σ 1 (q1 ^ (m.factorization q1)) * σ 1 (q2 ^ (m.factorization q2)) ∣ 5 * 2 ^ a := by
      rw [← hsm, sigma_eq_prod_primeFactors hm_pos.ne']
      have := Finset.prod_dvd_prod_of_subset _ _ (fun q => σ 1 (q ^ (m.factorization q))) hsub
      rwa [Finset.prod_pair hne] at this
    have h25 : 25 ∣ 5 * 2 ^ a := dvd_trans (mul_dvd_mul h51 h52) hprod_dvd
    have h5_2a : 5 ∣ 2 ^ a := by
      rcases h25 with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    have h5_2 : 5 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) h5_2a
    omega
  have hmersenne : ∀ q ∈ m.primeFactors, ¬ 5 ∣ σ 1 (q ^ (m.factorization q)) →
      ∃ r : ℕ, 2 ≤ r ∧ q = 2 ^ r - 1 ∧ σ 1 (q ^ (m.factorization q)) = 2 ^ r := by
    intro q hq h5nd
    have hdvd := hfactor_dvd q hq
    have hcop5 : Nat.Coprime (σ 1 (q ^ (m.factorization q))) 5 :=
      (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5nd |>.symm
    have hd2a : σ 1 (q ^ (m.factorization q)) ∣ 2 ^ a := hcop5.dvd_of_dvd_mul_left hdvd
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2a
    have he1 : 1 ≤ m.factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hq))
    have ⟨_, hr2, hqr⟩ := mersenne_of_sigma_prime_pow_eq_two_pow
      (Nat.prime_of_mem_primeFactors hq) (hq_odd q hq) he1 hr
    exact ⟨r, hr2, hqr, hr⟩
  let S5 := m.primeFactors.filter (fun q => 5 ∣ σ 1 (q ^ (m.factorization q)))
  let S3 := (m.primeFactors.filter (fun q => ¬ 5 ∣ σ 1 (q ^ (m.factorization q)))).erase 3
  have hbound_S3 :
      ∏ q ∈ S3, (σ 1 (q ^ (m.factorization q)) : ℚ) / (q ^ (m.factorization q) : ℚ) < 7 / 5 := by
    have hmem_mer : ∀ q ∈ S3, ∃ r : ℕ, 3 ≤ r ∧ q = 2 ^ r - 1 ∧
        (σ 1 (q ^ (m.factorization q)) : ℚ) / (q ^ (m.factorization q) : ℚ) =
          (2 ^ r : ℚ) / ((2 ^ r : ℚ) - 1) := by
      intro q hq
      have hq3 : q ≠ 3 := (Finset.mem_erase.mp hq).1
      have hqf := Finset.mem_filter.mp (Finset.mem_erase.mp hq).2
      obtain ⟨r, hr2, hqr, hsr⟩ := hmersenne q hqf.1 hqf.2
      have hr3 : 3 ≤ r := by
        by_contra hlt
        have hr_eq2 : r = 2 := by omega
        rw [hr_eq2] at hqr
        omega
      have he1 : m.factorization q = 1 :=
        (mersenne_of_sigma_prime_pow_eq_two_pow (Nat.prime_of_mem_primeFactors hqf.1)
          (hq_odd q hqf.1)
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hqf.1)))
          hsr).1
      refine ⟨r, hr3, hqr, ?_⟩
      rw [hsr, he1, pow_one, hqr]
      have h1le : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
      simp [Nat.cast_sub h1le]
    let f : ℕ → ℕ := fun q => Nat.log 2 (q + 1)
    have hf_eq : ∀ q ∈ S3, 3 ≤ f q ∧ q = 2 ^ (f q) - 1 ∧
        (σ 1 (q ^ (m.factorization q)) : ℚ) / (q ^ (m.factorization q) : ℚ) =
          (2 ^ (f q) : ℚ) / ((2 ^ (f q) : ℚ) - 1) := by
      intro q hq
      obtain ⟨r, hr3, hqr, hval⟩ := hmem_mer q hq
      have hfr : f q = r := by
        dsimp [f]
        have h1 : q + 1 = 2 ^ r := by
          have : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
          omega
        rw [h1, Nat.log_pow (by decide)]
      rw [hfr]
      exact ⟨hr3, hqr, hval⟩
    have hf_inj : Set.InjOn f S3 := by
      intro q1 h1 q2 h2 heq_f
      rw [(hf_eq q1 h1).2.1, (hf_eq q2 h2).2.1, heq_f]
    have hprod_S3 :
        ∏ q ∈ S3, (σ 1 (q ^ (m.factorization q)) : ℚ) / (q ^ (m.factorization q) : ℚ) =
        ∏ r ∈ S3.image f, ((2 ^ r : ℚ) / ((2 ^ r : ℚ) - 1)) := by
      rw [Finset.prod_image (fun a ha b hb hab => hf_inj ha hb hab)]
      refine Finset.prod_congr rfl fun q hq => (hf_eq q hq).2.2
    rw [hprod_S3]
    exact mersenne_prod_bound fun r hr => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
      exact (hf_eq q hq).1
  have hS3_pos : (0 : ℚ) <
      ∏ q ∈ S3, (σ 1 (q ^ (m.factorization q)) : ℚ) / (q ^ (m.factorization q) : ℚ) := by
    refine Finset.prod_pos fun q hq => ?_
    have hqf := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1
    have hpr := Nat.prime_of_mem_primeFactors hqf
    have hspos : 0 < σ 1 (q ^ (m.factorization q)) := by
      rw [ArithmeticFunction.sigma_apply_prime_pow hpr]
      exact Finset.sum_pos (fun i _ => Nat.pow_pos hpr.pos) ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hpr.pos
    exact div_pos (by exact_mod_cast hspos) (pow_pos hq_pos _)
  have hS5_card : S5.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun q1 h1 q2 h2 => ?_
    have h1' := Finset.mem_filter.mp h1
    have h2' := Finset.mem_filter.mp h2
    exact h5_unique q1 h1'.1 q2 h2'.1 h1'.2 h2'.2
  have hpart : (σ 1 m : ℚ) / (m : ℚ) =
      (∏ q ∈ S5, (σ 1 (q ^ (m.factorization q)) : ℚ) / (q ^ (m.factorization q) : ℚ)) *
      (∏ q ∈ m.primeFactors.filter (fun q => ¬ 5 ∣ σ 1 (q ^ (m.factorization q))),
        (σ 1 (q ^ (m.factorization q)) : ℚ) / (q ^ (m.factorization q) : ℚ)) := by
    rw [hprod_eq, Finset.prod_filter_mul_prod_filter_not]
  have htotal_lt : (σ 1 m : ℚ) / (m : ℚ) < 5 / 2 := by
    rw [hpart]
    by_cases h3_in : 3 ∈ m.primeFactors.filter (fun q => ¬ 5 ∣ σ 1 (q ^ (m.factorization q)))
    · have hmul3 :
          ∏ q ∈ m.primeFactors.filter (fun q => ¬ 5 ∣ σ 1 (q ^ (m.factorization q))),
            (σ 1 (q ^ (m.factorization q)) : ℚ) / (q ^ (m.factorization q) : ℚ) =
          ((σ 1 (3 ^ (m.factorization 3)) : ℚ) / (3 ^ (m.factorization 3) : ℚ)) *
          ∏ q ∈ S3, (σ 1 (q ^ (m.factorization q)) : ℚ) / (q ^ (m.factorization q) : ℚ) := by
        rw [← Finset.mul_prod_erase _ _ h3_in]
        push_cast
        rfl
      rw [hmul3]
      have h3_val : (σ 1 (3 ^ (m.factorization 3)) : ℚ) / (3 ^ (m.factorization 3) : ℚ) = 4 / 3 := by
        have h3f := Finset.mem_filter.mp h3_in
        obtain ⟨r, hr2, hqr, hsr⟩ := hmersenne 3 h3f.1 h3f.2
        have hr_eq2 : r = 2 := by
          by_contra hne
          have : 8 ≤ 2 ^ r := (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
          omega
        subst hr_eq2
        have he1 : m.factorization 3 = 1 :=
          (mersenne_of_sigma_prime_pow_eq_two_pow (by decide) (by decide)
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ h3f.1)))
            hsr).1
        rw [hsr, he1]
        norm_num
      rw [h3_val]
      have hS5_le :
          ∏ q ∈ S5, (σ 1 (q ^ (m.factorization q)) : ℚ) / (q ^ (m.factorization q) : ℚ) ≤ 5 / 4 := by
        rcases Finset.card_le_one_iff_subset_singleton.mp hS5_card with ⟨q0, hsub⟩
        by_cases hne : S5.Nonempty
        · obtain ⟨q, hq⟩ := hne
          have hq_eq : q = q0 := Finset.mem_singleton.mp (hsub hq)
          subst hq_eq
          have hS5_eq : S5 = {q} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hq)
          rw [hS5_eq, Finset.prod_singleton]
          have hqf := Finset.mem_filter.mp hq
          have hq_ne3 : q ≠ 3 := by
            intro h3; subst h3
            exact (Finset.mem_filter.mp h3_in).2 hqf.2
          have hq_pr := Nat.prime_of_mem_primeFactors hqf.1
          have hq5 : 5 ≤ q := by
            have := hq_pr.two_le
            have h4 : q ≠ 4 := by intro h4; subst h4; exact absurd hq_pr (by decide)
            have h2 : q ≠ 2 := by intro h2; subst h2; exact absurd (hq_odd 2 hqf.1) (by decide)
            omega
          have hlt := sigma_prime_pow_div_lt (k := m.factorization q) hq_pr
          have hq5_q : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq5
          have hrat : (q : ℚ) / ((q : ℚ) - 1) ≤ 5 / 4 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          exact le_trans hlt.le hrat
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
          norm_num
      have hS5_pos : (0 : ℚ) ≤
          ∏ q ∈ S5, (σ 1 (q ^ (m.factorization q)) : ℚ) / (q ^ (m.factorization q) : ℚ) := by
        refine Finset.prod_nonneg fun q _ => div_nonneg (Nat.cast_nonneg _) (by positivity)
      nlinarith
    · have hS3_eq :
          m.primeFactors.filter (fun q => ¬ 5 ∣ σ 1 (q ^ (m.factorization q))) = S3 :=
        (Finset.erase_eq_of_notMem h3_in).symm
      rw [hS3_eq]
      have hS5_le :
          ∏ q ∈ S5, (σ 1 (q ^ (m.factorization q)) : ℚ) / (q ^ (m.factorization q) : ℚ) ≤ 3 / 2 := by
        rcases Finset.card_le_one_iff_subset_singleton.mp hS5_card with ⟨q0, hsub⟩
        by_cases hne : S5.Nonempty
        · obtain ⟨q, hq⟩ := hne
          have hq_eq : q = q0 := Finset.mem_singleton.mp (hsub hq)
          subst hq_eq
          have hS5_eq : S5 = {q} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hq)
          rw [hS5_eq, Finset.prod_singleton]
          have hqf := Finset.mem_filter.mp hq
          have hq_pr := Nat.prime_of_mem_primeFactors hqf.1
          have hq3 : 3 ≤ q := by
            have := hq_pr.two_le
            have h2 : q ≠ 2 := by intro h2; subst h2; exact absurd (hq_odd 2 hqf.1) (by decide)
            omega
          have hlt := sigma_prime_pow_div_lt (k := m.factorization q) hq_pr
          have hq3_q : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq3
          have hrat : (q : ℚ) / ((q : ℚ) - 1) ≤ 3 / 2 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          exact le_trans hlt.le hrat
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
          norm_num
      nlinarith
  linarith
