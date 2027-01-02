import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-! Nothing meets all the conditions. From a = 5xy with a ≤ 75 and xy > 0 we get
1 ≤ xy ≤ 15; since y % 30 = 1 this forces y = 1 and 1 ≤ x ≤ 15.
Substituting y = 1 in the second quartic gives (2b - 854296875 x^10)^2 = 4 + 5 (15^7 x^10)^2.
Modulo 11 the right side is 8 when 11 ∤ x, and 8 is not a square mod 11; so 11 ∣ x and x = 11.
Modulo 13 the right side then is 2, again not a square mod 13. -/

namespace Aux

lemma sq_ne_11 (m : ℤ) : m ^ 2 % 11 ≠ 8 := by
  have hsq : m ^ 2 % 11 = (m % 11) ^ 2 % 11 := by
    rw [sq, Int.mul_emod, sq]
  rw [hsq]
  have h1 : 0 ≤ m % 11 := Int.emod_nonneg m (by norm_num)
  have h2 : m % 11 < 11 := Int.emod_lt_of_pos m (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m % 11 = (r : ℤ) := ⟨(m % 11).toNat, (Int.toNat_of_nonneg h1).symm⟩
  have hr11 : r < 11 := by
    have h3 : (r : ℤ) < 11 := by omega
    omega
  interval_cases r <;> (rw [hr]; norm_num)

lemma sq_ne_13 (m : ℤ) : m ^ 2 % 13 ≠ 2 := by
  have hsq : m ^ 2 % 13 = (m % 13) ^ 2 % 13 := by
    rw [sq, Int.mul_emod, sq]
  rw [hsq]
  have h1 : 0 ≤ m % 13 := Int.emod_nonneg m (by norm_num)
  have h2 : m % 13 < 13 := Int.emod_lt_of_pos m (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m % 13 = (r : ℤ) := ⟨(m % 13).toNat, (Int.toNat_of_nonneg h1).symm⟩
  have hr13 : r < 13 := by
    have h3 : (r : ℤ) < 13 := by omega
    omega
  interval_cases r <;> (rw [hr]; norm_num)

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro a b t hle u x y ha hb ht hcop h3b hq hax hxypos hux hxyc hu3 hu5 hy5dvd hy11dvd
    hx2 hy30 hy8 hu2 hu4 hu42 hu25 hb25 hb11 hb11a hb11b hmod2187 hmod625 hbquad hyquad
    hcontra
  -- 1 ≤ x*y ≤ 15
  have hxy15 : x * y ≤ 15 := by
    have h1 : (5 : ℤ) * (x * y) = (a : ℤ) := by rw [hax]; ring
    have h2 : (a : ℤ) ≤ 75 := by exact_mod_cast hle
    linarith
  -- |y| ≤ 15, so y % 30 = 1 forces y = 1
  have hyabs : |y| ≤ 15 := by
    have hxne : x ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hxypos
      exact lt_irrefl _ hxypos
    have hxabs : (1 : ℤ) ≤ |x| := Int.one_le_abs hxne
    have h1 : |y| ≤ |x| * |y| := by
      calc |y| = 1 * |y| := (one_mul _).symm
        _ ≤ |x| * |y| := by gcongr
    rw [← abs_mul, abs_of_pos hxypos] at h1
    linarith
  have hy1 : y = 1 := by
    have hb2 := abs_le.mp hyabs
    omega
  have hx15 : x ≤ 15 := by
    have h := hxy15
    rw [hy1, mul_one] at h
    exact h
  have hx1 : 1 ≤ x := by
    have h := hxypos
    rw [hy1, mul_one] at h
    omega
  -- the quartic becomes a square identity
  have hq : (1 : ℤ) = b ^ 2 - 854296875 * b * x ^ 10 + 145964630126953125 * x ^ 20 := by
    have h := hyquad
    rw [hy1] at h
    simpa using h
  have hm : (2 * b - 854296875 * x ^ 10) ^ 2 = 4 + 5 * (15 ^ 7 * x ^ 10) ^ 2 := by
    linear_combination -4 * hq
  -- modulo 11: 11 ∣ x
  have h11 : (11 : ℤ) ∣ x := by
    by_contra hnd
    have hfact : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have hx0 : ((x : ℤ) : ZMod 11) ≠ 0 := by
      intro hz
      exact hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd x 11).mp hz)
    have hf : ((x : ℤ) : ZMod 11) ^ 10 = 1 := by
      have h := @ZMod.pow_card_sub_one_eq_one 11 hfact ((x : ℤ) : ZMod 11) hx0
      simpa using h
    have h2 : ((x ^ 10 : ℤ) : ZMod 11) = ((1 : ℤ) : ZMod 11) := by
      push_cast
      simpa using hf
    have h3 := (ZMod.intCast_eq_intCast_iff' (x ^ 10) 1 11).mp h2
    have hx10mod : x ^ 10 % 11 = 1 := by
      have h3' : x ^ 10 % ((11 : ℕ) : ℤ) = ((1 : ℤ) % ((11 : ℕ) : ℤ)) := h3
      rw [show ((1 : ℤ) % ((11 : ℕ) : ℤ)) = 1 by norm_num] at h3'
      simpa using h3'
    -- the right side is 8 mod 11
    have hx20 : ((x ^ 10) ^ 2) % 11 = 1 := by
      rw [sq, Int.mul_emod, hx10mod]
      norm_num
    have hN : (4 + 5 * (15 ^ 7 * x ^ 10) ^ 2 : ℤ) % 11 = 8 := by
      have heq : (4 + 5 * (15 ^ 7 * x ^ 10) ^ 2 : ℤ) = 4 + (5 * 15 ^ 14) * (x ^ 10) ^ 2 := by
        ring
      rw [heq, Int.add_emod, Int.mul_emod, hx20]
      norm_num
    have hmod := congrArg (fun z : ℤ => z % 11) hm
    rw [hN] at hmod
    exact Aux.sq_ne_11 _ hmod
  have hx11 : x = 11 := by
    obtain ⟨k, hk⟩ := h11
    omega
  -- modulo 13: contradiction
  rw [hx11] at hm
  have hN13 : (4 + 5 * (15 ^ 7 * (11 : ℤ) ^ 10) ^ 2 : ℤ) % 13 = 2 := by norm_num
  have hmod13 := congrArg (fun z : ℤ => z % 13) hm
  rw [hN13] at hmod13
  exact Aux.sq_ne_13 _ hmod13
