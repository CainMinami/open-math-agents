import OMAReductions.R_SolitaryNumber_is_ten_solitary_R2

/-
Step SolitaryNumber.is_ten_solitary.R2.H1:
Ward (2008): no odd square multiple of 25 divisible by 3 is a friend of 10.

Proof:
  1. Since `3 ∣ m` and `IsSquare m`, we have `9 ∣ m`.
  2. If `81 ∣ m`, then `2025 = 81 * 25 ∣ m`, so abundancy monotonicity gives
     `σ(2025) * m ≤ σ(m) * 2025`, i.e., `3751 * 5 * m ≤ 9 * m * 2025`, contradicting `18755 > 18225`.
  3. Hence `v_3(m) = 2`, so `9` and `m / 9` are coprime and `σ(9) = 13` divides `σ(m)`.
  4. From `5 * σ(m) = 9 * m` and `gcd(13, 9) = 1`, we get `13 ∣ m`, hence `169 ∣ m` (as `m` is a square).
  5. Thus `38025 = 9 * 25 * 169 ∣ m`, so abundancy monotonicity gives
     `σ(38025) * m ≤ σ(m) * 38025`, i.e., `73749 * 5 * m ≤ 9 * m * 38025`, contradicting `368745 > 342225`.
-/

namespace OMA.Proof_SolitaryNumber_is_ten_solitary_R2_H1

open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma
open OMA.R_SolitaryNumber_is_ten_solitary_R2

private lemma sigma_2025 : σ 1 2025 = 3751 := by
  have h : (2025 : ℕ) = 3 ^ 4 * 5 ^ 2 := by norm_num
  have hcop : Nat.Coprime (3 ^ 4) (5 ^ 2) := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    sigma_prime_pow_eq Nat.prime_three 4, sigma_prime_pow_eq Nat.prime_five 2]
  norm_num [Finset.sum_range_succ]

private lemma sigma_38025 : σ 1 38025 = 73749 := by
  have h : (38025 : ℕ) = (3 ^ 2 * 5 ^ 2) * 13 ^ 2 := by norm_num
  have hcop1 : Nat.Coprime (3 ^ 2 * 5 ^ 2) (13 ^ 2) := by norm_num
  have hcop2 : Nat.Coprime (3 ^ 2) (5 ^ 2) := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
    sigma_prime_pow_eq Nat.prime_three 2, sigma_prime_pow_eq Nat.prime_five 2,
    sigma_prime_pow_eq hp13 2]
  norm_num [Finset.sum_range_succ]

end OMA.Proof_SolitaryNumber_is_ten_solitary_R2_H1

open scoped ArithmeticFunction.sigma in
theorem OMA.solution : OMA.R_SolitaryNumber_is_ten_solitary_R2.H1 := by
  intro m hm _ hsq h25 h3 hfr
  open Nat ArithmeticFunction OMA.R_SolitaryNumber_is_ten_solitary_R2
    OMA.Proof_SolitaryNumber_is_ten_solitary_R2_H1 in
  have h9 : 9 ∣ m := by
    obtain ⟨r, rfl⟩ := hsq
    have h3r : 3 ∣ r := (Nat.prime_three.dvd_mul.mp h3).elim id id
    obtain ⟨s, rfl⟩ := h3r
    exact ⟨s * s, by ring⟩
  have hnot81 : ¬ 81 ∣ m := by
    intro h81
    have h2025 : 2025 ∣ m := by
      have hcop : Nat.Coprime 81 25 := by norm_num
      simpa using hcop.mul_dvd_of_dvd_of_dvd h81 h25
    have hle := sigma_ge_of_dvd h2025 hm
    rw [sigma_2025] at hle
    linarith
  obtain ⟨k, hk⟩ := h9
  have hnot3k : ¬ 3 ∣ k := by
    intro h3k
    have h3sq : 9 ∣ k := by
      obtain ⟨r, hr⟩ := hsq
      have h3r : 3 ∣ r := (Nat.prime_three.dvd_mul.mp (hr ▸ h3)).elim id id
      obtain ⟨s, rfl⟩ := h3r
      have hks : k = s * s := by
        have : 9 * k = 9 * (s * s) := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
      rw [hks] at h3k ⊢
      have h3s : 3 ∣ s := (Nat.prime_three.dvd_mul.mp h3k).elim id id
      obtain ⟨t, rfl⟩ := h3s
      exact ⟨t * t, by ring⟩
    obtain ⟨t, rfl⟩ := h3sq
    exact hnot81 ⟨t, by linarith⟩
  have hcop9k : Nat.Coprime 9 k := by
    have hcop3 : Nat.Coprime 3 k := Nat.prime_three.coprime_iff_not_dvd.mpr hnot3k
    simpa [show (9 : ℕ) = 3 ^ 2 by norm_num] using hcop3.pow_left 2
  have hsig_split : σ 1 m = 13 * σ 1 k := by
    rw [hk, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop9k]
    have hsig9 : σ 1 9 = 13 := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, sigma_prime_pow_eq Nat.prime_three 2]
      norm_num [Finset.sum_range_succ]
    rw [hsig9]
  have h13 : 13 ∣ m := by
    have h13_9m : 13 ∣ 9 * m := ⟨5 * σ 1 k, by linarith [hfr, hsig_split]⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 13 9) h13_9m
  have h169 : 169 ∣ m := by
    obtain ⟨r, rfl⟩ := hsq
    have hp13 : Nat.Prime 13 := by norm_num
    have h13r : 13 ∣ r := (hp13.dvd_mul.mp h13).elim id id
    obtain ⟨s, rfl⟩ := h13r
    exact ⟨s * s, by ring⟩
  have h38025 : 38025 ∣ m := by
    have h225 : 225 ∣ m := by
      have hcop : Nat.Coprime 9 25 := by norm_num
      simpa using hcop.mul_dvd_of_dvd_of_dvd ⟨k, hk⟩ h25
    have hcop : Nat.Coprime 225 169 := by norm_num
    simpa using hcop.mul_dvd_of_dvd_of_dvd h225 h169
  have hle := sigma_ge_of_dvd h38025 hm
  rw [sigma_38025] at hle
  linarith
