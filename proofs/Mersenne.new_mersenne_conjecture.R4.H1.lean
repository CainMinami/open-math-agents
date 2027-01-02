import OMAReductions.R_Mersenne_new_mersenne_conjecture_R4
import Mathlib

/-
# Euler-Sophie Germain Theorem for the New Mersenne Conjecture

Proves `OMA.R_Mersenne_new_mersenne_conjecture_R4.H1`:
for every Sophie Germain prime `p ≥ 11` (`p.Prime ∧ (2 * p + 1).Prime`), `p` cannot be of
special form `2^k ± 1` or `4^k ± 3` (via mod-48 classification plus mod-5 Fermat exclusion
`4 ∣ k → 5 ∣ (2 * (2^k + 1) + 1)`), and `q = 2 * p + 1` satisfies `3 < q < (2^p + 1) / 3`
and `(2 : ZMod q) ^ (2 * p) = 1`, establishing `Mersenne.NewMersenneConjectureStatement p`.
-/

open Mersenne
open OMA.R_Mersenne_new_mersenne_conjecture_R4

lemma four_dvd_of_prime_two_pow_add_one {k : ℕ} (hk4 : 4 ≤ k) (hp : (2 ^ k + 1).Prime) :
    4 ∣ k := by
  by_contra h4
  have hodd_part : ∃ d m : ℕ, Odd d ∧ 1 < d ∧ k = d * m := by
    have hk0 : k ≠ 0 := by omega
    set v := k.factorization 2
    set d := k / 2 ^ v
    have hpow_dvd : 2 ^ v ∣ k := Nat.ordProj_dvd k 2
    have hkm : k = d * 2 ^ v := (Nat.div_mul_cancel hpow_dvd).symm
    have hd_odd : Odd d := by
      have hnot2 : ¬ 2 ∣ d := Nat.not_dvd_ordCompl Nat.prime_two hk0
      exact Nat.odd_iff.mpr (by omega)
    have hd1 : 1 < d := by
      by_contra hle
      have hd_eq : d = 1 := by
        have hd0 : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) hpow_dvd) (by positivity)
        omega
      rw [hd_eq, one_mul] at hkm
      have hv2 : 2 ≤ v := by
        by_contra hlt
        have : v ≤ 1 := by omega
        interval_cases v <;> omega
      have h4d : 4 ∣ 2 ^ v := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hv2
        exact ⟨2 ^ t, by rw [ht]; ring⟩
      rw [← hkm] at h4d
      exact h4 h4d
    exact ⟨d, 2 ^ v, hd_odd, hd1, hkm⟩
  obtain ⟨d, m, hd_odd, hd1, rfl⟩ := hodd_part
  have hm0 : 0 < m := by
    by_contra hm
    have : m = 0 := by omega
    rw [this, mul_zero] at hk4
    omega
  have hdvd : 2 ^ m + 1 ∣ 2 ^ (d * m) + 1 := by
    rw [mul_comm d m, pow_mul]
    have h := Odd.nat_add_dvd_pow_add_pow (x := 2 ^ m) (y := 1) hd_odd
    simpa using h
  have hgt1 : 1 < 2 ^ m + 1 := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega
  have hlt : 2 ^ m + 1 < 2 ^ (d * m) + 1 := by
    have hmlt : m < d * m := by nlinarith
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hmlt
    omega
  rcases hp.eq_one_or_self_of_dvd (2 ^ m + 1) hdvd with h1 | hself <;> omega

lemma two_pow_add_one_gt_six_mul_add_six {p : ℕ} (hp11 : 11 ≤ p) :
    6 * p + 6 ≤ 2 ^ p + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp11
  clear hp11
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (11 + (m + 1)) = 2 * 2 ^ (11 + m) := by ring
    omega

theorem OMA.solution : OMA.R_Mersenne_new_mersenne_conjecture_R4.H1 := by
  intro p hp hp11 hq
  have hns : ¬ Mersenne.Nat.IsSpecialForm p := by
    intro hs
    rcases mod48_of_isSpecialForm hp hp11 hs with h13 | h17 | h19 | h31
    · have h3dvd : 3 ∣ 2 * p + 1 := by omega
      rcases hq.eq_one_or_self_of_dvd 3 h3dvd with h1 | hself <;> omega
    · obtain ⟨k, h1 | h2 | h3 | h4⟩ := hs
      · have hk4 : 4 ≤ k := by
          by_contra hlt
          have : k ≤ 3 := by omega
          interval_cases k <;> omega
        have h4k : 4 ∣ k := four_dvd_of_prime_two_pow_add_one hk4 (h1 ▸ hp)
        obtain ⟨t, rfl⟩ := h4k
        have hmod5 : 2 ^ (4 * t) % 5 = 1 := by
          rw [pow_mul, show (2 ^ 4 : ℕ) = 16 by decide, Nat.pow_mod]
          simp
        have h5dvd : 5 ∣ 2 * p + 1 := by omega
        rcases hq.eq_one_or_self_of_dvd 5 h5dvd with h1' | hself <;> omega
      · have hk4 : 4 ≤ k := by
          by_contra hlt
          have : k ≤ 3 := by omega
          interval_cases k <;> omega
        have hpow_ge : 16 ≤ 2 ^ k := by
          calc 16 = 2 ^ 4 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk4
        rcases Nat.even_or_odd k with he | ho
        · have h16 := (two_pow_mod_48 hk4).1 he; omega
        · have h32 := (two_pow_mod_48 hk4).2 ho; omega
      · have hk2 : 2 ≤ k := by
          by_contra hlt
          have : k ≤ 1 := by omega
          interval_cases k <;> omega
        have h16 := four_pow_mod_48 hk2; omega
      · have hk2 : 2 ≤ k := by
          by_contra hlt
          have : k ≤ 1 := by omega
          interval_cases k <;> omega
        have hpow_ge : 16 ≤ 4 ^ k := by
          calc 16 = 4 ^ 2 := by decide
            _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk2
        have h16 := four_pow_mod_48 hk2; omega
    · have h3dvd : 3 ∣ 2 * p + 1 := by omega
      rcases hq.eq_one_or_self_of_dvd 3 h3dvd with h1 | hself <;> omega
    · have h3dvd : 3 ∣ 2 * p + 1 := by omega
      rcases hq.eq_one_or_self_of_dvd 3 h3dvd with h1 | hself <;> omega
  have : Fact (2 * p + 1).Prime := ⟨hq⟩
  have h2ne : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 (2 * p + 1)).mp h0
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hpow : (2 : ZMod (2 * p + 1)) ^ (2 * p) = 1 := by
    have hf := ZMod.pow_card_sub_one_eq_one h2ne
    simpa [Nat.add_sub_cancel] using hf
  have hq_lt : 2 * p + 1 < (2 ^ p + 1) / 3 := by
    have hgt := two_pow_add_one_gt_six_mul_add_six hp11
    omega
  exact nmc_of_not_special_of_cunningham_factor hp hp11 hns hq (by omega) hq_lt hpow
