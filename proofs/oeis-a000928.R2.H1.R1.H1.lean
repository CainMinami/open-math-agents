import OMAReductions.R_oeis_a000928_R2_H1_R1
import Mathlib

/-! Truncated factorial moments. -/

open Filter Topology Finset

theorem OMA.solution : OMA.R_oeis_a000928_R2_H1_R1.H1 := by
  intro n r t
  have splitD (i : ℕ) :
      n.descFactorial (r+i) = n.descFactorial r * (n-r).descFactorial i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, Nat.descFactorial_succ,ih,Nat.descFactorial_succ,
        Nat.sub_sub]
      ring
  have coeff (i : ℕ) :
      ((-1:ℝ)^i / i.factorial) * n.descFactorial (r+i) =
        (n.descFactorial r:ℝ) * ((-1:ℝ)^i * (n-r).choose i) := by
    rw [splitD,Nat.descFactorial_eq_factorial_mul_choose (n-r) i,
      Nat.cast_mul,Nat.cast_mul]
    have h : (i.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
    field_simp
  simp_rw [coeff]
  rw [← mul_sum,splitD,Nat.cast_mul]
  rcases lt_trichotomy n r with h|h|h
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h, h.ne]
  · subst n
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · rw [Nat.descFactorial_self]
      simp only [if_true,pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,sub_self,abs_zero]
      positivity
    · intro i _ hi
      rw [Nat.sub_self,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]
  · let b := n-r-1
    have eq : n-r = b+1 := by unfold b; omega
    have alt (s : ℕ) : (∑ i ∈ range (s+1), (-1:ℝ)^i * (b+1).choose i) =
        (-1:ℝ)^s * b.choose s := by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
    rw [if_neg h.ne',zero_sub,abs_neg,eq,alt,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,
      one_pow,one_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.choose_le_succ b t).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos t))
