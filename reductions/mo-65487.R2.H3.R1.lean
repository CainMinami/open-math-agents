import OMAReductions.R_mo_65487_R2

/-!
Derive the forced mod-3 prime witness (p = 1 mod 3, v_p(s) = 1 mod 3) from 3 | sigma 1 (s ^ 2),
and prove by an explicit abundancy bound (7/6 * 11/10 * 13/12 * 17/16 = 17017/11520 < 3/2) that
when neither 3 nor 5 divides s, s must have at least 5 distinct prime factors.
-/

namespace OMA.R_mo_65487_R2_H3_R1

open ArithmeticFunction Finset

private lemma sigma_prime_even_pow_mod3 {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p % 3 = 0 → sigma 1 (p ^ (2 * e)) % 3 = 1) ∧
    (p % 3 = 2 → sigma 1 (p ^ (2 * e)) % 3 = 1) ∧
    (p % 3 = 1 → sigma 1 (p ^ (2 * e)) % 3 = (2 * e + 1) % 3) := by
  rw [sigma_one_apply_prime_pow hp]
  refine ⟨fun h0 => ?_, fun h2 => ?_, fun h1 => ?_⟩
  · induction e with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
      have hp1 : p ^ (2 * k + 1) % 3 = 0 := by rw [Nat.pow_mod, h0, zero_pow (by omega)]; simp
      have hp2 : p ^ (2 * k + 2) % 3 = 0 := by rw [Nat.pow_mod, h0, zero_pow (by omega)]; simp
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
      omega
  · induction e with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
      have hp1 : p ^ (2 * k + 1) % 3 = 2 := by
        rw [Nat.pow_mod, h2, pow_succ, pow_mul]
        have : (2 ^ 2) ^ k % 3 = 1 := by
          rw [Nat.pow_mod]; norm_num
        omega
      have hp2 : p ^ (2 * k + 2) % 3 = 1 := by
        rw [Nat.pow_mod, h2, show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
        rw [Nat.pow_mod]; norm_num
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
      omega
  · induction e with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
      have hp1 : p ^ (2 * k + 1) % 3 = 1 := by rw [Nat.pow_mod, h1, one_pow]; rfl
      have hp2 : p ^ (2 * k + 2) % 3 = 1 := by rw [Nat.pow_mod, h1, one_pow]; rfl
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
      omega

private lemma exists_prime_mod3_eq1 {s : ℕ} (hs0 : s ≠ 0) (h3 : 3 ∣ sigma 1 (s ^ 2)) :
    ∃ p ∈ s.primeFactors, p % 3 = 1 ∧ s.factorization p % 3 = 1 := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hprod : sigma 1 (s ^ 2) = ∏ p ∈ (s ^ 2).primeFactors, sigma 1 (p ^ ((s ^ 2).factorization p)) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hs2]
    apply Finset.prod_congr rfl
    intro p hp
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    simp
  rw [hprod] at h3
  obtain ⟨p, hp, hpdvd⟩ := (Nat.Prime.prime (by decide : Nat.Prime 3)).dvd_finsetProd_iff _ |>.mp h3
  have hp_s : p ∈ s.primeFactors := by rwa [Nat.primeFactors_pow s (by decide : 2 ≠ 0)] at hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp_s
  have hfac : (s ^ 2).factorization p = 2 * s.factorization p := by
    rw [Nat.factorization_pow]; simp
  rw [hfac] at hpdvd
  have hmod0 : sigma 1 (p ^ (2 * s.factorization p)) % 3 = 0 := Nat.mod_eq_zero_of_dvd hpdvd
  have hcases := sigma_prime_even_pow_mod3 hprime (s.factorization p)
  have hlt : p % 3 < 3 := Nat.mod_lt _ (by omega)
  have hp1 : p % 3 = 1 := by
    interval_cases hpm : p % 3
    · have := hcases.1 rfl; omega
    · rfl
    · have := hcases.2.1 rfl; omega
  have he1 : s.factorization p % 3 = 1 := by
    have := hcases.2.2 hp1
    omega
  exact ⟨p, hp_s, hp1, he1⟩

private lemma sigma_ratio_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (sigma 1 (p ^ e) : ℚ) / (p ^ e : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hpe_pos : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) e
  have hsub_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  rw [div_lt_div_iff₀ hpe_pos hsub_pos]
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  have hgeom : (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1) = (p : ℚ) ^ (e + 1) - 1 := by
    clear hpe_pos
    induction e with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  rw [hgeom, pow_succ']
  linarith

private lemma prod_ratio_le_pow {S : Finset ℕ} {m : ℕ} (hm : 2 ≤ m)
    (hS : ∀ p ∈ S, m ≤ p) :
    (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ≤ ((m : ℚ) / ((m : ℚ) - 1)) ^ S.card := by
  have hle : ∀ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) ≤ (m : ℚ) / ((m : ℚ) - 1) := by
    intro p hp
    have hpm : (m : ℚ) ≤ p := by exact_mod_cast hS p hp
    have hm1 : (0 : ℚ) < (m : ℚ) - 1 := by
      have : (2 : ℚ) ≤ m := by exact_mod_cast hm
      linarith
    have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    rw [div_le_div_iff₀ hp1 hm1]
    nlinarith
  have hnonneg : ∀ p ∈ S, (0 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
    intro p hp
    have hpm : (2 : ℚ) ≤ p := by
      have := le_trans hm (hS p hp); exact_mod_cast this
    exact div_nonneg (by linarith) (by linarith)
  calc ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))
      ≤ ∏ _p ∈ S, ((m : ℚ) / ((m : ℚ) - 1)) := Finset.prod_le_prod hnonneg hle
    _ = ((m : ℚ) / ((m : ℚ) - 1)) ^ S.card := Finset.prod_const _

private lemma prod_bound_card_le_4 {S : Finset ℕ} (hcard : S.card ≤ 4)
    (hprimes : ∀ p ∈ S, p.Prime ∧ 7 ≤ p) :
    (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) < 3 / 2 := by
  have hge1 : ∀ (a : ℚ), 1 ≤ a → ∀ n ≤ 4, a ^ n ≤ a ^ 4 := by
    intro a ha n hn; exact pow_le_pow_right₀ ha hn
  by_cases h7 : 7 ∈ S
  · have hS7 : (S.erase 7).card ≤ 3 := by
      have := Finset.card_erase_of_mem h7; omega
    have hmul7 : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
        (7 / 6 : ℚ) * ∏ p ∈ S.erase 7, ((p : ℚ) / ((p : ℚ) - 1)) := by
      rw [← Finset.mul_prod_erase S _ h7]; norm_num
    rw [hmul7]
    by_cases h11 : 11 ∈ S.erase 7
    · have hS11 : ((S.erase 7).erase 11).card ≤ 2 := by
        have := Finset.card_erase_of_mem h11; omega
      have hmul11 : ∏ p ∈ S.erase 7, ((p : ℚ) / ((p : ℚ) - 1)) =
          (11 / 10 : ℚ) * ∏ p ∈ (S.erase 7).erase 11, ((p : ℚ) / ((p : ℚ) - 1)) := by
        rw [← Finset.mul_prod_erase (S.erase 7) _ h11]; norm_num
      rw [hmul11]
      set T := (S.erase 7).erase 11
      by_cases h13 : 13 ∈ T
      · have hT13 : (T.erase 13).card ≤ 1 := by
          have := Finset.card_erase_of_mem h13; omega
        have hmul13 : ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) =
            (13 / 12 : ℚ) * ∏ p ∈ T.erase 13, ((p : ℚ) / ((p : ℚ) - 1)) := by
          rw [← Finset.mul_prod_erase T _ h13]; norm_num
        rw [hmul13]
        have hge17 : ∀ p ∈ T.erase 13, 17 ≤ p := by
          intro p hp
          have hne13 : p ≠ 13 := (Finset.mem_erase.mp hp).1
          have hpT := (Finset.mem_erase.mp hp).2
          have hne11 : p ≠ 11 := (Finset.mem_erase.mp hpT).1
          have hp7 := (Finset.mem_erase.mp hpT).2
          have hne7 : p ≠ 7 := (Finset.mem_erase.mp hp7).1
          have hpS := (Finset.mem_erase.mp hp7).2
          have ⟨hpr, h7p⟩ := hprimes p hpS
          by_contra hlt
          interval_cases p <;> norm_num at hpr <;> omega
        have hbd := prod_ratio_le_pow (by omega : 2 ≤ 17) hge17
        have hpow : ((17 : ℚ) / ((17 : ℚ) - 1)) ^ (T.erase 13).card ≤ ((17 : ℚ) / ((17 : ℚ) - 1)) ^ 1 :=
          pow_le_pow_right₀ (by norm_num) hT13
        have hbd2 := le_trans hbd hpow
        norm_num at hbd2 ⊢
        linarith
      · have hge17 : ∀ p ∈ T, 17 ≤ p := by
          intro p hp
          have hne13 : p ≠ 13 := fun h => h13 (h ▸ hp)
          have hne11 : p ≠ 11 := (Finset.mem_erase.mp hp).1
          have hp7 := (Finset.mem_erase.mp hp).2
          have hne7 : p ≠ 7 := (Finset.mem_erase.mp hp7).1
          have hpS := (Finset.mem_erase.mp hp7).2
          have ⟨hpr, h7p⟩ := hprimes p hpS
          by_contra hlt
          interval_cases p <;> norm_num at hpr <;> omega
        have hbd := prod_ratio_le_pow (by omega : 2 ≤ 17) hge17
        have hpow : ((17 : ℚ) / ((17 : ℚ) - 1)) ^ T.card ≤ ((17 : ℚ) / ((17 : ℚ) - 1)) ^ 2 :=
          pow_le_pow_right₀ (by norm_num) hS11
        have hbd2 := le_trans hbd hpow
        norm_num at hbd2 ⊢
        linarith
    · have hge13 : ∀ p ∈ S.erase 7, 13 ≤ p := by
        intro p hp
        have hne11 : p ≠ 11 := fun h => h11 (h ▸ hp)
        have hne7 : p ≠ 7 := (Finset.mem_erase.mp hp).1
        have hpS := (Finset.mem_erase.mp hp).2
        have ⟨hpr, h7p⟩ := hprimes p hpS
        by_contra hlt
        interval_cases p <;> norm_num at hpr <;> omega
      have hbd := prod_ratio_le_pow (by omega : 2 ≤ 13) hge13
      have hpow : ((13 : ℚ) / ((13 : ℚ) - 1)) ^ (S.erase 7).card ≤ ((13 : ℚ) / ((13 : ℚ) - 1)) ^ 3 :=
        pow_le_pow_right₀ (by norm_num) hS7
      have hbd2 := le_trans hbd hpow
      norm_num at hbd2 ⊢
      linarith
  · have hge11 : ∀ p ∈ S, 11 ≤ p := by
      intro p hp
      have hne7 : p ≠ 7 := fun h => h7 (h ▸ hp)
      have ⟨hpr, h7p⟩ := hprimes p hp
      by_contra hlt
      interval_cases p <;> norm_num at hpr <;> omega
    have hbd := prod_ratio_le_pow (by omega : 2 ≤ 11) hge11
    have hpow := hge1 ((11 : ℚ) / ((11 : ℚ) - 1)) (by norm_num) S.card hcard
    have hbd2 := le_trans hbd hpow
    norm_num at hbd2 ⊢
    linarith

private lemma abundancy_elim {s : ℕ} (hodd : Odd s) (h3 : ¬ 3 ∣ s) (h5 : ¬ 5 ∣ s)
    (hcard : s.primeFactors.card ≤ 4) (heq : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) : False := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hodd
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hS_primes : ∀ p ∈ s.primeFactors, p.Prime ∧ 7 ≤ p := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h1 := Nat.odd_iff.mp hodd
      have h0 := Nat.mod_eq_zero_of_dvd hdvd
      omega
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ hdvd)
    have hp5 : p ≠ 5 := fun h => h5 (h ▸ hdvd)
    have hge7 : 7 ≤ p := by
      by_contra hlt
      have := hpr.two_le
      interval_cases p <;> norm_num at hpr <;> omega
    exact ⟨hpr, hge7⟩
  have hsig_prod : (sigma 1 (s ^ 2) : ℚ) =
      ∏ p ∈ s.primeFactors, (sigma 1 (p ^ (2 * s.factorization p)) : ℚ) := by
    have h := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hs2
    rw [Nat.primeFactors_pow s (by decide : 2 ≠ 0)] at h
    have h' : sigma 1 (s ^ 2) = ∏ p ∈ s.primeFactors, sigma 1 (p ^ (2 * s.factorization p)) := by
      rw [h]
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
      simp
    exact_mod_cast h'
  have hs2_prod : ((s ^ 2 : ℕ) : ℚ) = ∏ p ∈ s.primeFactors, ((p ^ (2 * s.factorization p) : ℕ) : ℚ) := by
    have h := Nat.prod_factorization_pow_eq_self hs2
    rw [Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow s (by decide : 2 ≠ 0)] at h
    have h' : s ^ 2 = ∏ p ∈ s.primeFactors, p ^ (2 * s.factorization p) := by
      rw [← h]
      apply Finset.prod_congr rfl
      intro p _
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact_mod_cast h'
  have hratio_lt : (sigma 1 (s ^ 2) : ℚ) / ((s ^ 2 : ℕ) : ℚ) <
      ∏ p ∈ s.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [hsig_prod, hs2_prod, ← Finset.prod_div_distrib]
    by_cases hne : s.primeFactors.Nonempty
    · refine Finset.prod_lt_prod_of_nonempty ?_ ?_ hne
      · intro p hp
        have hpr := (hS_primes p hp).1
        have h1 : 0 < sigma 1 (p ^ (2 * s.factorization p)) := by
          rw [sigma_apply]
          exact Finset.sum_pos (fun d hd => pow_pos (Nat.pos_of_mem_divisors hd) 1) ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ hpr.ne_zero)⟩
        have h2 : 0 < p ^ (2 * s.factorization p) := pow_pos hpr.pos _
        exact div_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2)
      · intro p hp
        have hpr := (hS_primes p hp).1
        simpa [Nat.cast_pow] using sigma_ratio_prime_pow hpr (2 * s.factorization p)
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hs1 : s = 1 := by
        by_contra hne1
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
        have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpd, hs0⟩
        simp [hne] at hmem
      subst hs1
      simp at heq
  have hbd := prod_bound_card_le_4 hcard hS_primes
  have hlt32 : (sigma 1 (s ^ 2) : ℚ) / ((s ^ 2 : ℕ) : ℚ) < 3 / 2 := lt_trans hratio_lt hbd
  have hs2_pos : (0 : ℚ) < ((s ^ 2 : ℕ) : ℚ) := by positivity
  have hmul_lt : 2 * (sigma 1 (s ^ 2) : ℚ) < 3 * ((s ^ 2 : ℕ) : ℚ) := by
    rw [div_lt_div_iff₀ hs2_pos (by norm_num : (0 : ℚ) < 2)] at hlt32
    linarith
  have heqQ : 2 * (sigma 1 (s ^ 2) : ℚ) = 3 * (((s ^ 2 : ℕ) : ℚ) + 1) := by exact_mod_cast heq
  linarith

/-- Case 3 | s, with the forced mod-3 witness prime p = 1 (mod 3), e_p = 1 (mod 3). -/
def H1 : Prop :=
  ∀ s : ℕ, Odd s → 3 ∣ s → 3 ≤ s.primeFactors.card →
    (∃ p ∈ s.primeFactors, p % 3 = 1 ∧ s.factorization p % 3 = 1) →
    2 * sigma 1 (s ^ 2) ≠ 3 * (s ^ 2 + 1)

/-- Case 3 does not divide s and 5 | s, with the forced mod-3 witness prime. -/
def H2 : Prop :=
  ∀ s : ℕ, Odd s → ¬ 3 ∣ s → 5 ∣ s → 3 ≤ s.primeFactors.card →
    (∃ p ∈ s.primeFactors, p % 3 = 1 ∧ s.factorization p % 3 = 1) →
    2 * sigma 1 (s ^ 2) ≠ 3 * (s ^ 2 + 1)

/-- Case neither 3 nor 5 divides s: abundancy forces at least 5 distinct prime factors, plus the mod-3 witness prime. -/
def H3 : Prop :=
  ∀ s : ℕ, Odd s → ¬ 3 ∣ s → ¬ 5 ∣ s → 5 ≤ s.primeFactors.card →
    (∃ p ∈ s.primeFactors, p % 3 = 1 ∧ s.factorization p % 3 = 1) →
    2 * sigma 1 (s ^ 2) ≠ 3 * (s ^ 2 + 1)

theorem main : H1 → H2 → H3 → OMA.R_mo_65487_R2.H3 := by
  intro h1 h2 h3 s hodd hcard heq
  have hs0 : s ≠ 0 := by rintro rfl; simp at hodd
  have h3sig : 3 ∣ sigma 1 (s ^ 2) := by
    have h3mul : 3 ∣ 2 * sigma 1 (s ^ 2) := ⟨s ^ 2 + 1, heq⟩
    exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3mul
  have hwit := exists_prime_mod3_eq1 hs0 h3sig
  by_cases hd3 : 3 ∣ s
  · exact h1 s hodd hd3 hcard hwit heq
  · by_cases hd5 : 5 ∣ s
    · exact h2 s hodd hd3 hd5 hcard hwit heq
    · by_cases hc4 : s.primeFactors.card ≤ 4
      · exact abundancy_elim hodd hd3 hd5 hc4 heq
      · exact h3 s hodd hd3 hd5 (by omega) hwit heq

end OMA.R_mo_65487_R2_H3_R1
