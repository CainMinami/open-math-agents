import OMAReductions.R_oeis_a215962_R1_H1_R1
import Mathlib

open OMA.S_oeis_a215962

lemma prime_condition (b p : ℕ) (hp : p.Prime) (hd : p ∣ 1 + b ^ 16384) :
    p = 2 ∨ 32768 ∣ p - 1 := by
  by_cases he : p = 2
  · exact Or.inl he
  right
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm he)⟩
  have h : 1 + (b : ZMod p) ^ 16384 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have hn : (b : ZMod p) ^ 16384 = -1 := eq_neg_of_add_eq_zero_right h
  have hbase : (b : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide), add_zero] at h
    exact one_ne_zero h
  have ho : orderOf (b : ZMod p) = 2 ^ (14 + 1) := by
    apply orderOf_eq_prime_pow (p := 2) (n := 14)
    · change (b : ZMod p) ^ 16384 ≠ 1
      rw [hn]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul]
      change ((b : ZMod p) ^ 16384) ^ 2 = 1
      rw [hn, neg_one_sq]
  have ht := ZMod.orderOf_dvd_card_sub_one hbase
  rw [ho] at ht
  exact ht

theorem OMA.solution : OMA.R_oeis_a215962_R1_H1_R1.H2 := prime_condition
