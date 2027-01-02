import OMAReductions.R_oeis_a266214_R2
import Mathlib

open OMA.S_oeis_a266214

namespace OMA.P_oeis_a266214_R2

lemma bern (k : ℕ) (hk : 0 < k) : padicValRat 2 (bernoulli (2 * k)) = -1 := by
  obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen k
  rw [← Finset.add_sum_erase _ _ (show 2 ∈ {p ∈ Finset.range (2 * k + 2) | p.Prime ∧ (p - 1) ∣ 2 * k} by
    simp [Nat.prime_two]; omega), ← add_assoc, ← sub_eq_iff_eq_add] at hm
  have h : padicNorm 2 (bernoulli (2 * k) + 1 / (2 : ℕ)) ≤ 1 := by
    rw [← hm]
    refine padicNorm.sub.trans (max_le (padicNorm.of_int _) (padicNorm.sum_le' (fun p hp => ?_) zero_le_one))
    rw [Finset.mem_erase, Finset.mem_filter] at hp
    rw [padicNorm.div, padicNorm.one, (padicNorm.nat_eq_one_iff _).mpr fun h => hp.1
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2.2.1).mp h).symm, div_one]
  have h2 : padicNorm 2 (-(1 / (2 : ℕ))) = 2 := by
    rw [padicNorm.neg, padicNorm.div, padicNorm.one, padicNorm.padicNorm_p_of_prime]
    norm_num
  have h3 := padicNorm.add_eq_max_of_ne (p := 2) (q := bernoulli (2 * k) + 1 / (2 : ℕ))
    (r := -(1 / (2 : ℕ))) (by linarith)
  rw [add_neg_cancel_right, h2, max_eq_right (by linarith)] at h3
  rw [padicNorm.eq_zpow_of_nonzero fun h => by simp [h] at h3] at h3
  have := zpow_right_injective₀ (a := (2 : ℚ)) two_pos (by norm_num) (h3.trans (zpow_one _).symm)
  omega

lemma numerator_even (q : ℚ) (hq : q ≠ 0) : 2 ∣ q.num.natAbs ↔ 0 < padicValRat 2 q := by
  have hn : q.num.natAbs ≠ 0 := by simpa
  have h : ¬ (2 ∣ q.num.natAbs ∧ 2 ∣ q.den) := fun h =>
    Nat.not_coprime_of_dvd_of_dvd one_lt_two h.1 h.2 q.reduced
  simp only [dvd_iff_padicValNat_ne_zero, hn, q.den_nz, Ne, not_false_eq_true] at h ⊢
  rw [padicValRat_def, padicValInt]
  omega

lemma ds (m : ℕ) : (Nat.digits 2 m).sum = m.bitIndices.length := by
  rw [Nat.digits_two_eq_bits]
  induction m using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases b <;> simp [Nat.bit_val, ← ih] <;> omega

lemma ds_char (m : ℕ) (hm : 0 < m) :
    (m = 1 ∨ ∃ i j, m = 2 ^ i + 2 ^ j) ↔ m.bitIndices.length ≤ 2 := by
  constructor
  · rintro (rfl | ⟨i, j, rfl⟩)
    · simp
    rcases eq_or_ne i j with rfl | h
    · simp [← two_mul, ← pow_succ']
    rw [← Finset.sum_pair (f := (2 ^ ·)) h, ← List.toFinset_card_of_nodup Nat.bitIndices_nodup,
      Finset.toFinset_bitIndices_sum_two_pow]
    exact Finset.card_le_two
  · intro h
    have e := Nat.sum_map_two_pow_bitIndices m
    match m.bitIndices, h, e with
    | [], _, e => simp at e; omega
    | [0], _, e => simp at e; omega
    | [i + 1], _, e => exact .inr ⟨i, i, by simp [← e, pow_succ, mul_two]⟩
    | [i, j], _, e => exact .inr ⟨i, j, by simp [← e]⟩
    | _ :: _ :: _ :: _, h, _ => simp at h

end OMA.P_oeis_a266214_R2

open OMA.P_oeis_a266214_R2 in
theorem OMA.solution : OMA.R_oeis_a266214_R2.H2 := by
  intro n hn he
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp he
  rw [g, Nat.dvd_gcd_iff, and_iff_right (dvd_mul_right 2 m), Nat.mul_div_cancel_left m two_pos,
    IsSumTwoPow2, ← not_or, ds_char m (by omega)]
  have hv := bern (2 * m) (by omega)
  have hb : bernoulli (2 * (2 * m)) ≠ 0 := fun h => by simp [h] at hv
  rw [r, numerator_even _ (div_ne_zero (mul_ne_zero (by positivity) hb) (by positivity)),
    padicValRat.div (mul_ne_zero (by positivity) hb) (by positivity),
    padicValRat.mul (by positivity) hb, padicValRat.pow,
    show padicValRat 2 2 = 1 from padicValRat.self one_lt_two, padicValRat.of_nat, hv]
  have h₂ := sub_one_mul_padicValNat_factorial (p := 2) (2 * (2 * m))
  have hle := Nat.digit_sum_le 2 (2 * (2 * m))
  simp only [ds, Nat.bitIndices_two_mul, List.length_map] at h₂ hle
  omega
