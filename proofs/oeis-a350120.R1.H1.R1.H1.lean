import OMAReductions.R_oeis_a350120_R1_H1_R1

open Nat

theorem OMA.solution : OMA.R_oeis_a350120_R1_H1_R1.H1 := by
  intro a r D hEq h7
  let N := 3 * (r * (r + 1)) + 1
  have hNeq : 3 * r * (r + 1) + 1 = N := by
    unfold N
    ring
  have hN : N = 7 ^ a * D := hNeq.symm.trans hEq
  have he : Even (r * (r + 1)) := by
    rcases even_or_odd r with hr | hr
    · exact hr.mul_right _
    · exact Even.mul_left (Odd.add_one hr) _
  have hoddN : Odd N := (he.mul_left 3).add_one
  have hoddD : Odd D := (odd_mul.mp (hN ▸ hoddN)).2
  have h2 : Coprime 2 D := coprime_two_left.mpr hoddD
  have hmod : N % 3 = 1 := by
    unfold N
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by decide : (1 : ℕ) < 3)]
  have h3 : Coprime 3 D := by
    have hp : Nat.Prime 3 := by decide
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hD
    have hNd : 3 ∣ N := dvd_trans hD (by
      rw [hN]
      exact dvd_mul_left D (7 ^ a))
    have hzero : N % 3 = 0 := dvd_iff_mod_eq_zero.mp hNd
    exact absurd (hmod.symm.trans hzero) one_ne_zero
  have h7c : Coprime 7 D := by
    have hp : Nat.Prime 7 := by decide
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hD
    apply h7
    rw [hEq, Nat.pow_succ]
    exact mul_dvd_mul_left (7 ^ a) hD
  have hfac : 2 * (147 * 7 ^ a) = 2 * 3 * 7 ^ (a + 2) := by
    have h147 : (147 : ℕ) = 3 * 7 ^ 2 := by decide
    rw [h147, mul_assoc, mul_assoc, ← pow_add]
    ring
  rw [hfac, coprime_comm]
  exact (h2.mul_left h3).mul_left (h7c.pow_left _)
