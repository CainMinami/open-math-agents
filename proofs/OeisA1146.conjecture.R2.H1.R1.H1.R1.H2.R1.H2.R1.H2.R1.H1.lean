import OMAReductions.R_OeisA1146_conjecture_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Write k = 12 * m with 101 <= m <= 200.  Then k^4 - 1 = (k^2 - 1) * (k^2 + 1), so
d = k^2 + 1 divides k^4 - 1 and hence would divide 2^k - 1.  But 2^k mod (k^2 + 1)
is not 1 for any of the 100 values k = 1212, 1224, ..., 2400 (2^k = (2^m)^12, and
each remainder is checked in the kernel).  So k^4 - 1 does not divide 2^k - 1 and
the hypotheses are false; q and its conditions are not needed.
-/

namespace Aux

lemma two_pow_mod_of_dvd (d k : ℕ) (hd : 1 < d) (h : d ∣ 2 ^ k - 1) : 2 ^ k % d = 1 := by
  obtain ⟨t, ht⟩ := h
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ k = d * t + 1 := by omega
  rw [h2, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hd]

lemma sq_add_one_dvd (m : ℕ) : ((12 * m) ^ 2 + 1) ∣ (12 * m) ^ 4 - 1 := by
  refine ⟨(12 * m) ^ 2 - 1, ?_⟩
  have h4 : (12 * m) ^ 4 = ((12 * m) ^ 2) ^ 2 := by ring
  have hsq : ((12 * m) ^ 2) ^ 2 - 1 ^ 2 = ((12 * m) ^ 2 + 1) * ((12 * m) ^ 2 - 1) :=
    sq_tsub_sq _ 1
  have h1 : ((1 : ℕ) ^ 2) = 1 := rfl
  rw [h1] at hsq
  rw [h4]
  exact hsq

end Aux

theorem OMA.solution :
    OMA.R_OeisA1146_conjecture_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k q h1 h2 h3 h12 hdiv hq hqk h6 h6b h3o
  obtain ⟨m, rfl⟩ := h12
  have hm1 : 101 ≤ m := by omega
  have hm2 : m ≤ 200 := by omega
  have hkey : 2 ^ (12 * m) % ((12 * m) ^ 2 + 1) = 1 :=
    Aux.two_pow_mod_of_dvd _ _ (by nlinarith) (dvd_trans (Aux.sq_add_one_dvd m) hdiv)
  have hkey2 : (2 ^ m) ^ 12 % ((12 * m) ^ 2 + 1) = 1 := by
    have hp : (2 ^ m) ^ 12 = 2 ^ (12 * m) := by
      rw [← pow_mul, Nat.mul_comm]
    rw [hp]
    exact hkey
  interval_cases m <;> exact absurd hkey2 (by decide)
