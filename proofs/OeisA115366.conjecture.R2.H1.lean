import OMAReductions.R_OeisA115366_conjecture_R2
import Mathlib

open Filter in
theorem OMA.solution : OMA.R_OeisA115366_conjecture_R2.H1 := by
  intro h
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (u := fun n => (OeisA115366.a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ)) (by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h (k + 1) k.succ_pos
    refine ⟨N, fun n hn => lt_of_le_of_lt ?_ hk⟩
    obtain ⟨hq, -, -, hc⟩ := hN n hn N le_rfl
    have hp := (hN N le_rfl n hn).1
    replace hp : (0 : ℝ) < Nat.primeCounting' (10 ^ n) := by exact_mod_cast hp
    replace hq : (0 : ℝ) < Nat.primeCounting' (10 ^ N) := by exact_mod_cast hq
    rw [Real.dist_eq, div_sub_div _ _ hp.ne' hq.ne', abs_div, abs_of_pos (mul_pos hp hq),
      div_le_div_iff₀ (mul_pos hp hq) (by positivity), one_mul, mul_comm]
    have := (Int.cast_le (R := ℝ)).mpr hc
    push_cast at this
    simpa only [mul_comm] using this)
  obtain ⟨N, hN⟩ := h 1 one_pos
  refine ⟨L, hL, ge_of_tendsto hL (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩),
    le_of_tendsto hL (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)⟩
  all_goals
    obtain ⟨hp, h1, h2, -⟩ := hN n hn n hn
    replace hp : (0 : ℝ) < Nat.primeCounting' (10 ^ n) := by exact_mod_cast hp
    have h1R : (177 : ℝ) * Nat.primeCounting' (10 ^ n) ≤ 100 * OeisA115366.a n := by exact_mod_cast h1
    have h2R : (100 : ℝ) * OeisA115366.a n ≤ 178 * Nat.primeCounting' (10 ^ n) := by exact_mod_cast h2
    first | rw [le_div_iff₀ hp] | rw [div_le_iff₀ hp]
    norm_num
    linarith
