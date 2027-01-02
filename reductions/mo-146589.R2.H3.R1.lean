import OMAReductions.R_mo_146589_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic

open ArithmeticFunction

namespace OMA.R_mo_146589_R2_H3_R1

/-- Case b = 1: all primes p ≡ 3 (mod 4) and small cases r = 2, 3 are eliminated. -/
def H1 : Prop :=
  ∀ r p : ℕ, 3 < r → p.Prime → p % 4 = 1 → (r ^ 2).Coprime p →
    (let m := r ^ 2; let a := m * m.totient;
      p + 1 ∣ 2 * (a - 1) ∧ IsSquare ((a : ZMod (sigma 1 m)) * ((a : ZMod (sigma 1 m)) + 8))) →
    ¬ ((r ^ 2 * p) * Nat.totient (r ^ 2 * p) ≡ 2 [MOD sigma 1 (r ^ 2 * p)])

/-- Case b = 2: 3 ∣ σ(2·r²) always holds, forcing p ≡ 5 (mod 12), 3 ∤ r,
    3 ∤ φ(2·r²), and 2 < r. -/
def H2 : Prop :=
  ∀ r p : ℕ, 2 < r → ¬ 3 ∣ r → ¬ 3 ∣ (2 * r ^ 2).totient → p.Prime → p % 12 = 5 →
    (2 * r ^ 2).Coprime p →
    (let m := 2 * r ^ 2; let a := m * m.totient;
      p + 1 ∣ 2 * (a - 1) ∧ IsSquare ((a : ZMod (sigma 1 m)) * ((a : ZMod (sigma 1 m)) + 8))) →
    ¬ ((2 * r ^ 2 * p) * Nat.totient (2 * r ^ 2 * p) ≡ 2 [MOD sigma 1 (2 * r ^ 2 * p)])

lemma sigma_prime_one {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have := sigma_one_apply_prime_pow (p := p) (i := 1) hp
  simpa [Finset.sum_range_succ, add_comm] using this

lemma p_mod_four_eq_one {m p : ℕ} (hm : 2 < m) (hp : p.Prime) (hodd : Odd p)
    (hcop : m.Coprime p) (hcong : (m * p) * Nat.totient (m * p) ≡ 2 [MOD sigma 1 (m * p)]) :
    p % 4 = 1 := by
  have h1 : 2 ∣ m.totient := even_iff_two_dvd.mp (Nat.totient_even hm)
  have h2 : 2 ∣ p.totient := by
    rw [Nat.totient_prime hp]
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have h4 : 4 ∣ (m * p) * Nat.totient (m * p) := by
    rw [Nat.totient_mul hcop]
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨m * p * a * b, by rw [ha, hb]; ring⟩
  have hnot4 : ¬ 4 ∣ sigma 1 (m * p) := by
    intro h4s
    have hmod4 := Nat.ModEq.of_dvd h4s hcong
    rw [Nat.ModEq] at hmod4
    have h0 := Nat.mod_eq_zero_of_dvd h4
    omega
  have hsig : sigma 1 (m * p) = sigma 1 m * (p + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_prime_one hp]
  obtain ⟨k, hk⟩ := hodd
  by_contra hne
  have h4p : 4 ∣ p + 1 := by omega
  exact hnot4 (hsig ▸ dvd_mul_of_dvd_right h4p _)

lemma three_dvd_sigma_two_pow_odd (k : ℕ) : 3 ∣ sigma 1 (2 ^ (2 * k + 1)) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  have hsum : (∑ i ∈ Finset.range (2 * k + 2), 2 ^ i) % 3 = 0 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : 2 ^ (2 * k + 2) % 3 = 1 := by
        rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, Nat.pow_mod]
        norm_num
      have h2 : 2 ^ (2 * k + 3) % 3 = 2 := by
        rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ, Nat.mul_mod, h1]
      omega
  exact Nat.dvd_of_mod_eq_zero hsum

lemma three_dvd_sigma_two_mul_sq {r : ℕ} (hr : r ≠ 0) : 3 ∣ sigma 1 (2 * r ^ 2) := by
  set n := 2 * r ^ 2
  have hn : n ≠ 0 := by positivity
  set e := n.factorization 2
  set u := n / 2 ^ e
  have h2e_dvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
  have hfac : n = 2 ^ e * u := (Nat.mul_div_cancel' h2e_dvd).symm
  have hcop : (2 ^ e).Coprime u := by
    apply Nat.Coprime.pow_left
    exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (Nat.not_dvd_ordCompl Nat.prime_two hn)
  have he_odd : Odd e := by
    have h1 : (2 * r ^ 2).factorization 2 = (2 : ℕ).factorization 2 + (r ^ 2).factorization 2 := by
      rw [Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hr)]; rfl
    have h2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
    have h3 : (r ^ 2).factorization 2 = 2 * r.factorization 2 := by
      rw [Nat.factorization_pow]; rfl
    refine ⟨r.factorization 2, ?_⟩
    change (2 * r ^ 2).factorization 2 = 2 * r.factorization 2 + 1
    omega
  obtain ⟨k, hk⟩ := he_odd
  rw [hfac, isMultiplicative_sigma.map_mul_of_coprime hcop, hk]
  exact dvd_mul_of_dvd_left (three_dvd_sigma_two_pow_odd k) _

theorem main : H1 → H2 → OMA.R_mo_146589_R2.H3 := by
  intro h1 h2 r b p hr hb hp hodd hcop hgt hcond hcong
  have hbm : 2 < b * r ^ 2 := by
    rcases hb with rfl | rfl <;> nlinarith
  have hp4 : p % 4 = 1 := p_mod_four_eq_one hbm hp hodd hcop hcong
  rcases hb with rfl | rfl
  · -- b = 1
    rw [one_mul] at hcop hgt hcond hcong
    by_cases hr3 : 3 < r
    · exact h1 r p hr3 hp hp4 hcop hcond hcong
    · have hr23 : r = 2 ∨ r = 3 := by omega
      rcases hr23 with rfl | rfl
      · -- r = 2, m = 4, a = 8, p + 1 ∣ 14
        have hdvd : p + 1 ∣ 14 := by
          have : (4 : ℕ).totient = 2 := by decide
          simpa [this] using hcond.1
        have hp_eq : p = 13 := by
          have h14 : (14 : ℕ) = 2 * 7 := by decide
          have h7 : Nat.Prime 7 := by decide
          rw [h14] at hdvd
          obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hdvd
          rcases Nat.prime_two.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
          rcases h7.eq_one_or_self_of_dvd b hb with rfl | rfl <;> omega
        subst hp_eq
        have h4 : (2 ^ 2 * 13) * Nat.totient (2 ^ 2 * 13) = 1248 := by decide
        have hs : sigma 1 (2 ^ 2 * 13) = 98 := by decide
        rw [h4, hs] at hcong
        exact absurd hcong (by decide)
      · -- r = 3, m = 9, a = 54, p + 1 ∣ 106
        have hdvd : p + 1 ∣ 106 := by
          have : (9 : ℕ).totient = 6 := by decide
          simpa [this] using hcond.1
        have hp_cases : p + 1 = 1 ∨ p + 1 = 2 ∨ p + 1 = 53 ∨ p + 1 = 106 := by
          have h106 : (106 : ℕ) = 2 * 53 := by decide
          have h53 : Nat.Prime 53 := by decide
          rw [h106] at hdvd
          obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hdvd
          rcases Nat.prime_two.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
          rcases h53.eq_one_or_self_of_dvd b hb with rfl | rfl <;> omega
        rcases hp_cases with h | h | h | h
        · omega
        · omega
        · have : p = 52 := by omega
          subst this; exact absurd hp (by decide)
        · have : p = 105 := by omega
          subst this; exact absurd hp (by decide)
  · -- b = 2
    have h3s : 3 ∣ sigma 1 (2 * r ^ 2 * p) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
      exact dvd_mul_of_dvd_left (three_dvd_sigma_two_mul_sq (by omega)) _
    have hmod3 : (2 * r ^ 2 * p) * Nat.totient (2 * r ^ 2 * p) ≡ 2 [MOD 3] :=
      Nat.ModEq.of_dvd h3s hcong
    have hnot3 : ¬ 3 ∣ (2 * r ^ 2 * p) * Nat.totient (2 * r ^ 2 * p) := by
      intro hd
      rw [Nat.ModEq] at hmod3
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    have hr3 : ¬ 3 ∣ r := by
      intro h3r
      apply hnot3
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow h3r (by norm_num)) 2) p) _
    have htot3 : ¬ 3 ∣ (2 * r ^ 2).totient := by
      intro h3t
      apply hnot3
      rw [Nat.totient_mul hcop]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3t _) _
    have hp12 : p % 12 = 5 := by
      have hp_ne3 : p ≠ 3 := by omega
      have hnot3_p1 : ¬ 3 ∣ p - 1 := by
        intro h3p1
        apply hnot3
        rw [Nat.totient_mul hcop, Nat.totient_prime hp]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h3p1 _) _
      have hp_mod3 : p % 3 ≠ 0 := by
        intro h0
        have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hp_mod3_ne1 : p % 3 ≠ 1 := by
        intro h1
        exact hnot3_p1 (by omega)
      omega
    by_cases hr2 : 2 < r
    · exact h2 r p hr2 hr3 htot3 hp hp12 hcop hcond hcong
    · have hr_eq : r = 2 := by omega
      subst hr_eq
      have hdvd : p + 1 ∣ 62 := by
        have : Nat.totient 8 = 4 := by decide
        simpa [this] using hcond.1
      have hcases : p + 1 = 1 ∨ p + 1 = 2 ∨ p + 1 = 31 ∨ p + 1 = 62 := by
        have h62 : (62 : ℕ) = 2 * 31 := by decide
        have h31 : Nat.Prime 31 := by decide
        have h2 : Nat.Prime 2 := Nat.prime_two
        rw [h62] at hdvd
        obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hdvd
        rcases h2.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
        rcases h31.eq_one_or_self_of_dvd b hb with rfl | rfl <;> omega
      rcases hcases with h | h | h | h <;> omega

end OMA.R_mo_146589_R2_H3_R1
