import OMAReductions.R_oeis_a000928_R2_H1_R1
import Mathlib

/-! Truncated factorial moments. -/

open Filter Topology Finset

theorem OMA.solution : OMA.R_oeis_a000928_R2_H1_R1.H2 := by
  intro P h r t d point
  let c := fun i : ℕ => (-1:ℝ)^i / i.factorial
  let E := fun p => (if h p = r then (r.factorial:ℝ) else 0) -
    ∑ i ∈ range (t+1), c i * (h p).descFactorial (r+i)
  have bd : |∑ p ∈ P, E p| ≤ ∑ p ∈ P, ((h p).descFactorial (r+t):ℝ) :=
    (abs_sum_le_sum_abs E P).trans (sum_le_sum fun p _ => point (h p))
  have eq : ∑ p ∈ P, E p = (r.factorial:ℝ) * (P.filter fun p => h p = r).card -
      ∑ i ∈ range (t+1), c i * (∑ p ∈ P, ((h p).descFactorial (r+i):ℝ)) := by
    unfold E
    rw [sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_comm, sum_comm (s := P)]
    simp_rw [mul_sum]
  have hdiv := div_le_div_of_nonneg_right bd (Nat.cast_nonneg (α := ℝ) d)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d),← abs_div,eq,sub_div,sum_div] at hdiv
  simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d),mul_div_assoc] at hdiv
  exact hdiv
