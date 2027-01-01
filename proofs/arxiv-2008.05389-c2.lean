import OMAStatements.S_arxiv_2008_05389_c2
import Mathlib

open OMA.S_arxiv_2008_05389_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_05389_c2.main := by
  intro ι a b r hr ha c
  constructor
  · intro h i
    -- test the disc at the point `c + r • a i`, the farthest point in the direction `a i`
    have hmem : c + r • a i ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : c + r • a i - c = r • a i := by abel
      rw [this, norm_smul, ha i, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
    have hp := h hmem i
    have hsq : inner ℝ (a i) (a i) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, ha i]; norm_num
    rw [inner_add_right, inner_smul_right, hsq, mul_one] at hp
    show inner ℝ (a i) c ≤ b i - r
    linarith
  · intro hc x hx i
    have hci : inner ℝ (a i) c ≤ b i - r := hc i
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hsplit : inner ℝ (a i) x = inner ℝ (a i) c + inner ℝ (a i) (x - c) := by
      rw [← inner_add_right]
      congr 1
      abel
    have hcs : inner ℝ (a i) (x - c) ≤ ‖a i‖ * ‖x - c‖ := real_inner_le_norm _ _
    rw [ha i, one_mul] at hcs
    show inner ℝ (a i) x ≤ b i
    linarith
