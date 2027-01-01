import OMAReductions.R_oeis_a080735_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Filter Finset Topology

theorem OMA.solution : OMA.R_oeis_a080735_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro g C pos S avg area
  have parts (n : ℕ) : (∑ i ∈ range n, (g i : ℝ)) +
      (∑ i ∈ range n, S i) = (n:ℝ)*S n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have eq : S (n+1) = S n + (g n:ℝ)/((n:ℝ)+1) := by
        unfold S
        rw [sum_range_succ]
      rw [sum_range_succ,sum_range_succ,eq,Nat.cast_succ]
      have mul := mul_div_cancel₀ (g n:ℝ) (by positivity : (n:ℝ)+1 ≠ 0)
      linarith only [ih,mul]
  have nt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have no : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop nt
  have two : Tendsto (fun n : ℕ => 2/(n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp nt)
  have time : Tendsto (fun n : ℕ =>
      ((2 + n + ∑ i ∈ range n, g i : ℕ) : ℝ)/(n:ℝ)^2) atTop (𝓝 (C/2)) := by
    have h := (two.add no).add (avg.sub area)
    rw [show (0:ℝ)+0+(C-C/2) = C/2 by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    push_cast
    have nz : (n:ℝ) ≠ 0 := by positivity
    field_simp
    linarith only [parts n]
  simpa only [inv_div] using time.inv₀ (by positivity)

