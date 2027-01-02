import OMAReductions.R_oeis_a230360_R2_H1_R1
import Mathlib

/-! Count matches to arbitrary sets of residues by orthogonality. -/

open Finset

private lemma orth (M : ℕ) (hM : M ≠ 0) (w : ℂ) (hw : IsPrimitiveRoot w M)
    (m y : ℕ) (hy : y < M) :
    (∑ j ∈ range M, (w^j)^m * ((w^j)⁻¹)^y) = if m%M = y then (M:ℂ) else 0 := by
  have hpow : w^m = w^(m%M) := by
    calc
      w^m = w^(m%M + M*(m/M)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul w M, hw.pow_eq_one, one_pow, mul_one]
  have hz : w^y ≠ 0 := pow_ne_zero _ (hw.ne_zero hM)
  have row (j : ℕ) : (w^j)^m * ((w^j)⁻¹)^y = (w^m / w^y)^j := by
    rw [inv_pow, div_pow, div_eq_mul_inv, ← pow_mul, ← pow_mul w j y,
      ← pow_mul w m j, ← pow_mul w y j, mul_comm j m, mul_comm j y]
  simp_rw [row]
  split_ifs with h
  · rw [hpow,h,div_self hz]
    simp
  · have hne : w^m / w^y ≠ 1 := fun he =>
      h (hw.pow_inj (Nat.mod_lt _ (by omega)) hy (hpow.symm.trans ((div_eq_one_iff_eq hz).mp he)))
    have hroot : (w^m / w^y)^M = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul w y M, mul_comm m M, mul_comm y M,
        pow_mul, pow_mul w M, hw.pow_eq_one]
      simp
    rw [geom_sum_eq hne, hroot, sub_self, zero_div]

theorem coincidence (M : ℕ) (hM : M ≠ 0) (w : ℂ) (hw : IsPrimitiveRoot w M)
    (s t : Finset ℕ) (ht : ∀ y ∈ t, y < M) :
    (∑ j ∈ range M, (∑ m ∈ s, (w^j)^m) * (∑ y ∈ t, ((w^j)⁻¹)^y)) =
      (M:ℂ) * #(s.filter fun m => m%M ∈ t) := by
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  have each (m : ℕ) :
      (∑ j ∈ range M, ∑ y ∈ t, (w^j)^m * ((w^j)⁻¹)^y) =
        if m%M ∈ t then (M:ℂ) else 0 := by
    rw [sum_comm]
    calc
      _ = ∑ y ∈ t, if m%M = y then (M:ℂ) else 0 :=
        sum_congr rfl fun y hy => orth M hM w hw m y (ht y hy)
      _ = _ := by simp
  simp_rw [each]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem OMA.solution : OMA.R_oeis_a230360_R2_H1_R1.H2 := coincidence
