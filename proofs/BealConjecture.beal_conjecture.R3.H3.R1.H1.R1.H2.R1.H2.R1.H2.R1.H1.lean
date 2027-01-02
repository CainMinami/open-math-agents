import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Suppose (a^k + b^k)/(a + b) = t^k.  Since k is odd, (a + b) divides a^k + b^k, so
a^k + b^k = (a + b) * t^k = (s * t)^k (as a + b = s^k).  Put c = s * t; then b < c.

The hypothesis ruling out a prime q with no q-th power congruent to k and no two
nonzero q-th powers summing to -1 excludes k = 5 (take q = 11, where fifth powers
are 0, 1, -1).  So k ≥ 11; then s ≥ 2 gives a + b = s^k ≥ 2^11, hence b ≥ 2048 - a.

Write c^k = b^k + a^k.  Since c > b, c^k ≥ (b + 1) * b^(k - 1) = b^k + b^(k - 1),
so a^k ≥ b^(k - 1).  But a ≤ 600 (300 < a unused) gives a^k ≤ 600^k, while b ≥ 1448 and k ≥ 11 give
600^k = 600^11 * 600^(k-11) < 1448^10 * 600^(k-11) ≤ 1448^10 * 1448^(k-11) = 1448^(k-1) ≤ b^(k-1).
Contradiction.
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b k r s t hlo ha600 ha0 hb0 hcop hkp hodd hk7 hk3 hr hkab hs hsr ht2 hkab2 hnex heq
  -- Case k = 5 or k ≥ 11.
  have hkcase : k = 5 ∨ 11 ≤ k := by
    rcases hodd with ⟨m, hm⟩
    by_cases h5 : k = 5
    · exact Or.inl h5
    · right
      have hkge2 := hkp.two_le
      by_contra hlt
      have hk10 : k < 11 := Nat.lt_of_not_ge hlt
      have hkge5 : 5 ≤ k := by omega
      have h6 : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
      rcases h6 with hk | hk | hk | hk | hk | hk
      · exact absurd hk h5
      · omega
      · exact absurd hk hk7
      · omega
      · subst hk; exact absurd hkp (by decide)
      · omega
  rcases hkcase with hk5 | hk11
  · -- k = 5 is ruled out by the hypothesis with q = 11.
    subst hk5
    exact hnex ⟨11, by norm_num, by decide, by decide⟩
  · -- k ≥ 11: the main argument.
    rw [hsr] at hs heq
    have hdvd : a + b ∣ a ^ k + b ^ k := hodd.nat_add_dvd_pow_add_pow a b
    have hmul : (a + b) * t ^ k = a ^ k + b ^ k := by
      rw [← heq]
      exact Nat.mul_div_cancel' hdvd
    set c := s * t with hc
    have hceq : c ^ k = a ^ k + b ^ k := by
      rw [hc, mul_pow, ← hs, hmul]
    have hak_pos : 0 < a ^ k := pow_pos ha0 k
    have hck_gt : b ^ k < c ^ k := by
      rw [hceq]; omega
    have hbc : b < c := by
      by_contra h
      have hle : c ≤ b := Nat.le_of_not_lt h
      have hk_le : c ^ k ≤ b ^ k := Nat.pow_le_pow_left hle k
      omega
    -- bound b from below
    have hs2 : 2 ≤ s := by
      by_contra h
      have hle1 : s ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h)
      have h1 : s ^ k ≤ 1 := by
        calc s ^ k ≤ 1 ^ k := Nat.pow_le_pow_left hle1 k
          _ = 1 := one_pow k
      omega
    have hb1448 : 1448 ≤ b := by
      have h2k : 2 ^ k ≤ s ^ k := Nat.pow_le_pow_left hs2 k
      have h2048 : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk11
      omega
    -- lower bound for a^k
    have hk1 : 1 ≤ k := by omega
    have hpowb : b ^ (k - 1) ≤ c ^ (k - 1) := Nat.pow_le_pow_left hbc.le (k - 1)
    have hprod : (b + 1) * b ^ (k - 1) ≤ c * c ^ (k - 1) :=
      Nat.mul_le_mul hbc hpowb
    have hcleft : (b + 1) * b ^ (k - 1) = b ^ k + b ^ (k - 1) := by
      rw [add_mul, one_mul, mul_comm b (b ^ (k - 1)), ← pow_succ, Nat.sub_add_cancel hk1]
    have hcright : c * c ^ (k - 1) = c ^ k := by
      rw [mul_comm c (c ^ (k - 1)), ← pow_succ, Nat.sub_add_cancel hk1]
    have hck_ge : b ^ k + b ^ (k - 1) ≤ c ^ k := by omega
    have ha_ge : b ^ (k - 1) ≤ a ^ k := by omega
    -- upper bound for a^k
    have ha_le : a ^ k ≤ 600 ^ k := Nat.pow_le_pow_left ha600 k
    have hAlt : 600 ^ k < b ^ (k - 1) := by
      have hpow_b : 1448 ^ (k - 1) ≤ b ^ (k - 1) := Nat.pow_le_pow_left hb1448 (k - 1)
      have hbase : 600 ^ k < 1448 ^ (k - 1) := by
        have h11 : 600 ^ 11 < 1448 ^ 10 := by norm_num
        have h2 : 600 ^ (k - 11) ≤ 1448 ^ (k - 11) :=
          Nat.pow_le_pow_left (by norm_num) (k - 11)
        calc 600 ^ k = 600 ^ 11 * 600 ^ (k - 11) := by
              rw [← pow_add]
              congr 1
              omega
          _ < 1448 ^ 10 * 600 ^ (k - 11) := by
              exact Nat.mul_lt_mul_of_pos_right h11 (pow_pos (by norm_num) (k - 11))
          _ ≤ 1448 ^ 10 * 1448 ^ (k - 11) := by
              apply Nat.mul_le_mul_left
              exact h2
          _ = 1448 ^ (k - 1) := by
              rw [← pow_add]; congr 1; omega
      exact lt_of_lt_of_le hbase hpow_b
    omega
