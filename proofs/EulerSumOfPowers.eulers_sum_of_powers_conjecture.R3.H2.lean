import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R3
import Mathlib

/-
Proof of `EulerSumOfPowers.eulers_sum_of_powers_conjecture.R3.H2` (uniform-summand collapse:
`n * c ^ k = b ^ k` with `1 < n` forces `c ∣ b`, `2 ≤ b / c`, and `k < 2 ^ k ≤ (b / c) ^ k = n`,
contradicting `n < k`).
-/

private lemma lt_two_pow_esp : ∀ k : ℕ, k < 2 ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := lt_two_pow_esp k
    rw [pow_succ]
    omega

theorem OMA.solution : OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R3.H2 := by
  intro n k b a hn hk hnk ha hconst hsum
  let i0 : Fin n := ⟨0, by omega⟩
  let c : ℕ := a i0
  have hc : 0 < c := ha i0
  have hL : ∑ i : Fin n, (a i) ^ k = n * c ^ k := by
    have : ∑ i : Fin n, (a i) ^ k = ∑ _i : Fin n, c ^ k :=
      Finset.sum_congr rfl fun i _ => by rw [hconst i i0]
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hL] at hsum
  have hb_pos : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0, zero_pow (by omega : k ≠ 0)] at hsum
    have hpos : 0 < n * c ^ k := Nat.mul_pos (by omega) (Nat.pow_pos hc)
    omega
  let g : ℕ := Nat.gcd c b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b hc
  let u : ℕ := c / g
  let v : ℕ := b / g
  have hu_mul : g * u = c := Nat.mul_div_cancel' (Nat.gcd_dvd_left c b)
  have hv_mul : g * v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right c b)
  have hcop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_pow : (u ^ k).Coprime (v ^ k) := (hcop.pow_left k).pow_right k
  have hred : n * u ^ k = v ^ k := by
    have hmul : g ^ k * (n * u ^ k) = g ^ k * v ^ k := by
      calc g ^ k * (n * u ^ k) = n * (g * u) ^ k := by rw [mul_pow]; ring
        _ = n * c ^ k := by rw [hu_mul]
        _ = b ^ k := hsum
        _ = (g * v) ^ k := by rw [hv_mul]
        _ = g ^ k * v ^ k := by rw [mul_pow]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos) hmul
  have hu_dvd : u ^ k ∣ v ^ k := ⟨n, by rw [← hred, mul_comm]⟩
  have hu1 : u ^ k = 1 := Nat.eq_one_of_dvd_one (hcop_pow.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) hu_dvd)
  have hv_eq : n = v ^ k := by rw [hu1, mul_one] at hred; exact hred
  have hv_pos : 0 < v := Nat.div_pos (Nat.le_of_dvd hb_pos (Nat.gcd_dvd_right c b)) hg_pos
  have hv2 : 2 ≤ v := by
    by_contra hlt
    have hv1 : v = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) hv_pos
    rw [hv1, one_pow] at hv_eq
    omega
  have h2k : k < 2 ^ k := lt_two_pow_esp k
  have hpow : 2 ^ k ≤ v ^ k := Nat.pow_le_pow_left hv2 k
  omega
