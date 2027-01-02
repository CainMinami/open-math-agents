import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R4

/-
# Four-Runner Lonely Runner Theorem (Betke-Wills 1972)

Proves the four-runner case (`H1`: `k = 3` strictly increasing positive real speeds
`0 < v 0 < v 1 < v 2` with gap `1 / 4`).

Proof: rescale time by `s = t * v 0`, setting `u = v 1 / v 0 > 1` and `w = v 2 / v 0 > u`,
and argue by contradiction with three tools:
`C`: a time `s ∈ [1/4, 3/4]` good for `u` and `w` solves the problem.
`I m`: the interval of times in `[1/4, 3/4]` with `s * u ∈ [m + 1/4, m + 3/4]` is long enough
to contain a time good for `w`.
`W m n p`: the explicit time `s = p / (4 * w)` is good.

Cases: `w ≤ 3` is handled by `W` with `p = 3`. Otherwise `I` handles `u > 5` and every pair
with `2 * u ≤ w * (3 - u)` or `2 * u ≤ w * (3 * u - 5)`. What is left has `9 / 5 < u < 15 / 7`
and `w < 5`, where `p = 5` or `p = 9` works.
-/

section

open OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R4

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R4.H1 := by
  intro v hpos hmono
  have h0 := hpos 0
  let u := v 1 / v 0
  let w := v 2 / v 0
  have hu : 1 < u := (one_lt_div h0).2 (hmono (by decide))
  have huw : u < w := div_lt_div_of_pos_right (hmono (by decide)) h0
  have hw : 0 < w := by linarith
  by_contra H
  have C (m : ℤ) (s : ℝ) (a : 1/4 ≤ s) (b : s ≤ 3/4) (c : m+1/4 ≤ s*u) (d : s*u ≤ m+3/4)
      (h : dist ((s*w : ℝ) : UnitAddCircle) 0 ≥ 1/4) : False := by
    refine H ⟨s / v 0, div_nonneg (by linarith) h0.le, fun i => ?_⟩
    rw [div_mul_comm, mul_comm]
    fin_cases i
    · exact dist_coe_zero_ge_of_Icc_r4 0 (by simpa [h0.ne'] using a) (by simp [h0.ne']; linarith)
    exacts [dist_coe_zero_ge_of_Icc_r4 m c (d.trans (by linarith)), h]
  have I (m : ℤ) (h1 : 2*u ≤ w*(3*u-4*m-1)) (h2 : 2*u ≤ w*(4*m+3-u)) : False := by
    obtain ⟨s, a, b, h⟩ := exists_good_in_interval_r4 (a := max u (4*m+1) / (4*u))
      (b := min (3*u) (4*m+3) / (4*u)) (δ := 1/4) hw (by norm_num) (by norm_num) (by
        rw [← sub_div, mul_div_assoc' w, le_div_iff₀ (by linarith), max_def, min_def]
        split_ifs <;> nlinarith)
    rw [div_le_iff₀ (by linarith), max_le_iff] at a
    rw [le_div_iff₀ (by linarith), le_min_iff] at b
    refine C m s ?_ ?_ ?_ ?_ h <;> nlinarith
  have W (m n : ℤ) (p : ℝ) (a : w ≤ p) (b : p ≤ 3*w) (c : (4*m+1)*w ≤ p*u) (d : p*u ≤ (4*m+3)*w)
      (e : 4*n+1 ≤ p) (f : p ≤ 4*n+3) : False := by
    obtain ⟨s, rfl⟩ : ∃ s, p = s*(4*w) := ⟨p/(4*w), by field_simp⟩
    refine C m s ?_ ?_ ?_ ?_ (dist_coe_zero_ge_of_Icc_r4 n ?_ ?_) <;> nlinarith
  rcases le_or_gt w 3 with g | g
  · refine W 0 0 3 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
  have h5 : u ≤ 5 := le_of_not_gt fun h => I ⌈(u-1)/4⌉
    (by nlinarith [Int.ceil_lt_add_one ((u-1)/4)]) (by nlinarith [Int.le_ceil ((u-1)/4)])
  have a : w*(3-u) < 2*u := lt_of_not_ge fun h => I 0 (by push_cast; nlinarith) (by simpa)
  have b : w*(3*u-5) < 2*u := lt_of_not_ge fun h =>
    I 1 (by push_cast; linarith) (by push_cast; nlinarith)
  have c : 9/5 < u := by nlinarith
  have d : u < 15/7 := by nlinarith
  have e : w < 5 := by nlinarith
  rcases le_or_gt (5*u) (3*w) with f | f <;>
    [refine W 0 1 5 ?_ ?_ ?_ ?_ ?_ ?_; refine W 1 2 9 ?_ ?_ ?_ ?_ ?_ ?_] <;> push_cast <;> linarith

end
