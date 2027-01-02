import OMAStatements.S_arxiv_1804_03165_c2
import Mathlib

namespace W01A

open Polynomial Finset

theorem span_eq (n : ℕ) (hn : 1 ≤ n) :
    Ideal.span {C (n : ℚ) * X ^ n} = Ideal.span {(X : ℚ[X]) ^ n} := by
  have hu : IsUnit (C (n : ℚ)) := by
    apply Polynomial.isUnit_C.mpr
    exact (isUnit_iff_ne_zero).mpr (by exact_mod_cast (by omega : n ≠ 0))
  exact Ideal.span_singleton_mul_left_unit hu _

theorem euler (n : ℕ) (q : ℚ) (hq : q ≠ 0) :
    (q - q⁻¹) * ∑ k ∈ range n, q ^ ((2 * k : ℤ) + 1 - n) = q ^ (n : ℤ) - q ^ (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have key : ∀ k : ℕ, q ^ ((2 * k : ℤ) + 1 - ((m + 1 : ℕ) : ℤ)) = q⁻¹ * q ^ ((2 * k : ℤ) + 1 - m) := by
      intro k
      rw [← zpow_neg_one, ← zpow_add₀ hq]; congr 1; push_cast; ring
    rw [sum_range_succ]
    simp_rw [key]
    rw [← mul_sum, mul_add, mul_left_comm, ih]
    have b1 : q ^ ((2 * (m : ℕ) : ℤ) + 1 - (m : ℤ)) = q * q ^ (m : ℤ) := by
      rw [← zpow_one_add₀ hq]; congr 1; ring
    have b2 : q ^ (((m + 1 : ℕ) : ℤ)) = q * q ^ (m : ℤ) := by
      rw [← zpow_one_add₀ hq]; congr 1; push_cast; ring
    have b3 : q ^ (-((m + 1 : ℕ) : ℤ)) = q⁻¹ * q ^ (-(m : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hq]; congr 1; push_cast; ring
    rw [b1, b2, b3]
    field_simp
    ring

end W01A

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03165_c2.main := by
  intro n hn
  refine ⟨?_, W01A.span_eq n hn, ?_, fun q hq => W01A.euler n q hq⟩
  · intro p r h
    have hne : (C (n : ℚ) * X ^ n : ℚ[X]) ≠ 0 := by
      apply mul_ne_zero
      · exact Polynomial.C_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 0))
      · exact pow_ne_zero _ X_ne_zero
    exact mul_left_cancel₀ hne h
  · rw [W01A.span_eq n hn]
    have hm : ((X : ℚ[X]) ^ n).Monic := monic_X_pow n
    have := (AdjoinRoot.powerBasis' hm).finrank
    rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow] at this
    exact this
