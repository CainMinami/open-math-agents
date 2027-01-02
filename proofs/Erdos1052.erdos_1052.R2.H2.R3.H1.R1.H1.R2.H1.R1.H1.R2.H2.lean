import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R2.H2.R2
-- Credit: @muhuuh
-- Every p ∈ S is an odd prime (2 divides 2^a·c), so 2 | 1 + p, and 8 | 1 + p when p ≡ 7 mod 8. Hence
-- 8^k · 2^m divides ∏ (1 + p), where k + m = |S| counts the two classes, i.e. 2^(2k + |S|) does.
-- By the balance ∏ (1 + p) divides 2^(a+1) · (c · ∏ p), whose odd part c · ∏ p is coprime to 2.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R1_H1_R2.H2 := by
  intro c a S hc ha hS heq
  have h (p) (hp : p ∈ S) : p % 2 = 1 := (hS p hp).1.eq_two_or_odd.resolve_left fun h =>
    (hS p hp).2 (h ▸ (dvd_pow_self 2 (by omega : a ≠ 0)).mul_right c)
  have := (Finset.prod_dvd_prod_of_dvd (fun p => 2 ^ (1 + if p % 8 = 7 then 2 else 0)) _
    fun p hp => by
      have := h p hp
      split_ifs <;> norm_num <;> omega).trans (Dvd.intro_left _ heq)
  rw [Finset.prod_pow_eq_pow_sum, show 2 * (2 ^ a * c) * ∏ p ∈ S, p =
    2 ^ (a + 1) * (c * ∏ p ∈ S, p) by ring] at this
  have := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (((Nat.coprime_two_left.2 hc).mul_right
    (Nat.Coprime.prod_right fun p hp => Nat.coprime_two_left.2
      (Nat.odd_iff.2 (h p hp)))).pow_left _ |>.dvd_of_dvd_mul_right this)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite,
    smul_eq_mul] at this
  omega
