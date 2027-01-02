import OMAReductions.R_mo_370047_R1_H2_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic

open ArithmeticFunction

namespace OMA.R_mo_370047_R1_H2_R2_H3_R1

/-- Case x is an odd prime power p^(2k+1) with k ≥ 1: y is odd, 4 ∣ σ(y),
    and the mod-3 and mod-5 exponent exclusions hold. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → Odd p → 1 ≤ k →
    (p % 3 = 1 → (2 * k + 1) % 3 ≠ 1) →
    (p % 5 = 1 → (2 * k + 1) % 5 ≠ 2) →
    let x := p ^ (2 * k + 1)
    let y := sigma 1 (x ^ 2)
    Odd y → ¬ IsSquare y → sigma 1 y < 2 * y → ¬ 3 ∣ y → ¬ 5 ∣ y →
    8 ≤ y.primeFactors.card → 4 ∣ sigma 1 y → sigma 1 y ≠ 2 * x * sigma 1 x

/-- Case x has at least two distinct prime factors: y is odd, 4 ∣ σ(y),
    and both mod-3 and mod-5 exponent exclusions hold. -/
def H2 : Prop :=
  ∀ x : ℕ, Odd x → 1 < x → ¬ IsSquare x → ¬ x.Prime → ¬ Squarefree x →
    2 ≤ x.primeFactors.card →
    (∀ p ∈ x.primeFactors, p % 3 = 1 → x.factorization p % 3 ≠ 1) →
    (∀ p ∈ x.primeFactors, p % 5 = 1 → x.factorization p % 5 ≠ 2) →
    (∀ p m : ℕ, x = p * m → p.Prime → ¬ p ∣ m → 201 < m ∧ p < (sigma 1 (m ^ 2)) ^ 4) →
    let y := sigma 1 (x ^ 2)
    Odd y → ¬ IsSquare y → sigma 1 y < 2 * y → ¬ 3 ∣ y → ¬ 5 ∣ y →
    8 ≤ y.primeFactors.card → 4 ∣ sigma 1 y → sigma 1 y ≠ 2 * x * sigma 1 x

lemma sigma_prod_coprime {S : Finset ℕ} {f : ℕ → ℕ}
    (hcop : (S : Set ℕ).Pairwise (fun a b => (f a).Coprime (f b))) :
    sigma 1 (∏ a ∈ S, f a) = ∏ a ∈ S, sigma 1 (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [isMultiplicative_sigma.map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : (f a).Coprime (∏ b ∈ s, f b) := by
      refine Nat.Coprime.prod_right fun b hb => ?_
      exact hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_a, ih]
    exact hcop.mono (Finset.subset_insert a s)

lemma sigma_eq_prod_factorization {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ (n.factorization p)) := by
  have hfac : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hn).symm
  conv_lhs => rw [hfac]
  refine sigma_prod_coprime fun p hp q hq hne => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hq' := Nat.prime_of_mem_primeFactors hq
  exact ((Nat.coprime_primes hp' hq').mpr hne).pow _ _

lemma odd_of_dvd_odd {a b : ℕ} (hodd : Odd b) (hdvd : a ∣ b) : Odd a := by
  rw [Nat.odd_iff]
  obtain ⟨k, hk⟩ := hdvd
  have hbo := Nat.odd_iff.mp hodd
  by_contra h
  have h2a : a % 2 = 0 := by omega
  have : (a * k) % 2 = 0 := by rw [Nat.mul_mod, h2a]; simp
  omega

lemma odd_sigma_odd_sq {x : ℕ} (hodd : Odd x) : Odd (sigma 1 (x ^ 2)) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hodd
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  rw [sigma_eq_prod_factorization hx2]
  refine Finset.prod_induction _ (fun n => Odd n) (fun _ _ ha hb => ha.mul hb) odd_one ?_
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpodd : Odd p := odd_of_dvd_odd hodd (hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp))
  have hexp : (x ^ 2).factorization p = 2 * x.factorization p := by
    rw [Nat.factorization_pow]; rfl
  rw [hexp, sigma_one_apply_prime_pow hpr, Nat.odd_iff]
  induction (x.factorization p) with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
    have hp1 : p ^ (2 * k + 1) % 2 = 1 := by
      rw [Nat.pow_mod, Nat.odd_iff.mp hpodd, one_pow]; rfl
    have hp2 : p ^ (2 * k + 2) % 2 = 1 := by
      rw [Nat.pow_mod, Nat.odd_iff.mp hpodd, one_pow]; rfl
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    omega

lemma two_dvd_sigma_of_odd_not_sq {x : ℕ} (hodd : Odd x) (hnsq : ¬ IsSquare x) :
    2 ∣ sigma 1 x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hodd
  have hex : ∃ p ∈ x.primeFactors, Odd (x.factorization p) := by
    by_contra hall
    push Not at hall
    apply hnsq
    refine ⟨∏ p ∈ x.primeFactors, p ^ (x.factorization p / 2), ?_⟩
    rw [← Finset.prod_mul_distrib]
    have hfac := (Nat.prod_factorization_pow_eq_self hx0).symm
    conv_lhs => rw [hfac]
    apply Finset.prod_congr rfl
    intro p hp
    have hev : Even (x.factorization p) := Nat.not_odd_iff_even.mp (hall p hp)
    rw [← pow_add]
    congr 1
    obtain ⟨k, hk⟩ := hev
    omega
  obtain ⟨p, hp, hodd_e⟩ := hex
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpodd : Odd p := odd_of_dvd_odd hodd (Nat.dvd_of_mem_primeFactors hp)
  have h2sp : 2 ∣ sigma 1 (p ^ (x.factorization p)) := by
    rw [sigma_one_apply_prime_pow hpr]
    obtain ⟨k, hk⟩ := hodd_e
    rw [hk]
    have hsum : (∑ i ∈ Finset.range (2 * k + 2), p ^ i) % 2 = 0 := by
      clear hk
      induction k with
      | zero =>
        simp only [mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
        have := Nat.odd_iff.mp hpodd
        omega
      | succ k ih =>
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
        have hp1 : p ^ (2 * k + 2) % 2 = 1 := by
          rw [Nat.pow_mod, Nat.odd_iff.mp hpodd, one_pow]; rfl
        have hp2 : p ^ (2 * k + 3) % 2 = 1 := by
          rw [Nat.pow_mod, Nat.odd_iff.mp hpodd, one_pow]; rfl
        rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega]
        omega
    exact Nat.dvd_of_mod_eq_zero hsum
  rw [sigma_eq_prod_factorization hx0]
  exact dvd_trans h2sp (Finset.dvd_prod_of_mem _ hp)

lemma sigma_prime_even_pow_mod_of_eq1 {p e m : ℕ} (hp : p.Prime) (hm : 1 < m) (h1 : p % m = 1) :
    sigma 1 (p ^ (2 * e)) % m = (2 * e + 1) % m := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
    have hp1 : p ^ (2 * k + 1) % m = 1 := by
      rw [Nat.pow_mod, h1, one_pow]; exact Nat.mod_eq_of_lt hm
    have hp2 : p ^ (2 * k + 2) % m = 1 := by
      rw [Nat.pow_mod, h1, one_pow]; exact Nat.mod_eq_of_lt hm
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    have h1m : 1 % m = 1 := Nat.mod_eq_of_lt hm
    conv_lhs => rw [Nat.add_mod, Nat.add_mod (∑ i ∈ _, _), ih, hp1, hp2]
    conv_rhs => rw [show 2 * k + 2 + 1 = (2 * k + 1) + 1 + 1 by omega, Nat.add_mod, Nat.add_mod (2 * k + 1), h1m]

lemma prime_mod3_exp_ne1 {x : ℕ} (hx0 : x ≠ 0) (hnot3 : ¬ 3 ∣ sigma 1 (x ^ 2)) :
    ∀ p ∈ x.primeFactors, p % 3 = 1 → x.factorization p % 3 ≠ 1 := by
  intro p hp hp1 he1
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hp_mem2 : p ∈ (x ^ 2).primeFactors := by
    rw [Nat.primeFactors_pow x (by norm_num)]; exact hp
  have hexp : (x ^ 2).factorization p = 2 * x.factorization p := by
    rw [Nat.factorization_pow]; rfl
  have h3sp : 3 ∣ sigma 1 (p ^ ((x ^ 2).factorization p)) := by
    rw [hexp]
    have hmod := sigma_prime_even_pow_mod_of_eq1 hpr (by norm_num : 1 < 3) hp1 (e := x.factorization p)
    exact Nat.dvd_of_mod_eq_zero (by omega)
  apply hnot3
  rw [sigma_eq_prod_factorization hx2]
  exact dvd_trans h3sp (Finset.dvd_prod_of_mem _ hp_mem2)

lemma prime_mod5_exp_ne2 {x : ℕ} (hx0 : x ≠ 0) (hnot5 : ¬ 5 ∣ sigma 1 (x ^ 2)) :
    ∀ p ∈ x.primeFactors, p % 5 = 1 → x.factorization p % 5 ≠ 2 := by
  intro p hp hp1 he2
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hp_mem2 : p ∈ (x ^ 2).primeFactors := by
    rw [Nat.primeFactors_pow x (by norm_num)]; exact hp
  have hexp : (x ^ 2).factorization p = 2 * x.factorization p := by
    rw [Nat.factorization_pow]; rfl
  have h5sp : 5 ∣ sigma 1 (p ^ ((x ^ 2).factorization p)) := by
    rw [hexp]
    have hmod := sigma_prime_even_pow_mod_of_eq1 hpr (by norm_num : 1 < 5) hp1 (e := x.factorization p)
    exact Nat.dvd_of_mod_eq_zero (by omega)
  apply hnot5
  rw [sigma_eq_prod_factorization hx2]
  exact dvd_trans h5sp (Finset.dvd_prod_of_mem _ hp_mem2)

theorem main : H1 → H2 → OMA.R_mo_370047_R1_H2_R2.H3 := by
  intro h1 h2 x hodd hx1 hnsq hnp hpm y hnsqy hlt hnot3 hnot5 hnsqf hcard heq
  have hx0 : x ≠ 0 := by omega
  have hoddy : Odd y := odd_sigma_odd_sq hodd
  have h4_dvd : 4 ∣ sigma 1 y := by
    rw [heq]
    obtain ⟨c, hc⟩ := two_dvd_sigma_of_odd_not_sq hodd hnsq
    exact ⟨x * c, by rw [hc]; ring⟩
  have hcond3 : ∀ p ∈ x.primeFactors, p % 3 = 1 → x.factorization p % 3 ≠ 1 :=
    prime_mod3_exp_ne1 hx0 hnot3
  have hcond5 : ∀ p ∈ x.primeFactors, p % 5 = 1 → x.factorization p % 5 ≠ 2 :=
    prime_mod5_exp_ne2 hx0 hnot5
  by_cases hcard2 : 2 ≤ x.primeFactors.card
  · exact h2 x hodd hx1 hnsq hnp hnsqf hcard2 hcond3 hcond5 hpm hoddy hnsqy hlt hnot3 hnot5 hcard h4_dvd heq
  · have hle1 : x.primeFactors.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | hc1
    · exfalso
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
      have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpd, hx0⟩
      rw [Finset.card_eq_zero] at h0
      simp [h0] at hmem
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
      have hmem : p ∈ x.primeFactors := by rw [hp_eq]; simp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hmem
      have hpodd : Odd p := odd_of_dvd_odd hodd (Nat.dvd_of_mem_primeFactors hmem)
      have hfac : x = p ^ (x.factorization p) := by
        have h : x = ∏ q ∈ x.primeFactors, q ^ (x.factorization q) :=
          (Nat.prod_factorization_pow_eq_self hx0).symm
        rw [hp_eq, Finset.prod_singleton] at h
        exact h
      have he_odd : Odd (x.factorization p) := by
        by_contra hnot
        have hev : Even (x.factorization p) := Nat.not_odd_iff_even.mp hnot
        obtain ⟨k, hk⟩ := hev
        apply hnsq
        exact ⟨p ^ k, by rw [hfac, hk, ← pow_add]⟩
      obtain ⟨k, hk⟩ := he_odd
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        rw [hk, mul_zero, zero_add, pow_one] at hfac
        exact hnp (hfac ▸ hpr)
      have h3p : p % 3 = 1 → (2 * k + 1) % 3 ≠ 1 := fun h => hk ▸ hcond3 p hmem h
      have h5p : p % 5 = 1 → (2 * k + 1) % 5 ≠ 2 := fun h => hk ▸ hcond5 p hmem h
      have hx_eq : x = p ^ (2 * k + 1) := hk ▸ hfac
      subst hx_eq
      exact h1 p k hpr hpodd hk1 h3p h5p hoddy hnsqy hlt hnot3 hnot5 hcard h4_dvd heq

end OMA.R_mo_370047_R1_H2_R2_H3_R1
