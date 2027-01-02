import OMAReductions.R_oeis_a000928_R2_H1_R1
import Mathlib

/-! Truncated factorial moments. -/

open Filter Topology Finset

theorem OMA.solution : OMA.R_oeis_a000928_R2_H1_R1.H3 := by
  intro F M c err moments r
  let A := fun (k t x : ℕ) => ∑ i ∈ range (t+1), c i * M x (k+i)
  have cancels (s : ℕ) : Tendsto
      (fun x => 2*(∑ i ∈ range s, c i * M x (r+1+i)) -
        ∑ i ∈ range s, c i * M x (r+i)) atTop (𝓝 0) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have v := ((moments (r+1+s)).const_mul 2).sub (moments (r+s))
      rw [show 2*(1/2:ℝ)^(r+1+s)-(1/2:ℝ)^(r+s) = 0 by
        rw [show r+1+s=r+s+1 by omega,pow_succ]; ring] at v
      have h := ih.add (v.const_mul (c s))
      rw [mul_zero,add_zero] at h
      refine h.congr' (Eventually.of_forall fun x => ?_)
      simp only [sum_range_succ]
      ring
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have small : Tendsto (fun t : ℕ =>
      2*(1/2:ℝ)^(r+1+t)+(1/2:ℝ)^(r+t)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa only [pow_add,mul_zero,add_zero] using
      ((h.const_mul ((1/2:ℝ)^(r+1))).const_mul 2).add (h.const_mul ((1/2:ℝ)^r))
  obtain ⟨t,ht⟩ := (small.eventually_lt_const hε).exists
  have l : Tendsto (fun x => 2*A (r+1) t x - A r t x) atTop (𝓝 0) := cancels (t+1)
  have bound := l.abs.add (((moments (r+1+t)).const_mul 2).add (moments (r+t)))
  rw [abs_zero,zero_add] at bound
  filter_upwards [bound.eventually_lt_const ht] with x hx
  have h1 : |F x (r+1) - A (r+1) t x| ≤ M x (r+1+t) := err _ _ _
  have h2 : |F x r - A r t x| ≤ M x (r+t) := err _ _ _
  rw [Real.dist_eq,sub_zero]
  apply abs_lt.mpr
  constructor <;> linarith only [hx,(abs_le.mp h1).1,(abs_le.mp h1).2,
    (abs_le.mp h2).1,(abs_le.mp h2).2,le_abs_self (2*A (r+1) t x - A r t x),
    neg_le_abs (2*A (r+1) t x - A r t x)]
