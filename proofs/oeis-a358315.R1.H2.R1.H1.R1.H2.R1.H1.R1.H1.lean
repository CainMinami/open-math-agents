import OMAReductions.R_oeis_a358315_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Shift the summation index by r and cancel the binomial coefficient
against the factorial. The remaining series is the exponential.
-/

open Filter Finset Topology

private theorem poisson (x : ℝ) (r : ℕ) :
    HasSum (fun k : ℕ => ((k+r).choose r : ℝ) *
      (Real.exp (-x) * x^(k+r) / (k+r).factorial)) (x^r / r.factorial) := by
  have series := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at series
  have s := series.mul_left (Real.exp (-x) * x^r / r.factorial)
  have lim : Real.exp (-x) * x^r / (r.factorial:ℝ) * Real.exp x = x^r / r.factorial := by
    rw [Real.exp_neg]
    have pos := Real.exp_pos x
    field_simp
  rw [lim] at s
  refine s.congr_fun (fun k => ?_)
  rw [Nat.cast_choose ℝ (show r ≤ k+r by omega),Nat.add_sub_cancel,pow_add]
  have hk : (k.factorial:ℝ) ≠ 0 := by positivity
  have hr : (r.factorial:ℝ) ≠ 0 := by positivity
  have hkr : ((k+r).factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem OMA.solution : OMA.R_oeis_a358315_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro r
  exact (poisson (1/6) r).tendsto_sum_nat
