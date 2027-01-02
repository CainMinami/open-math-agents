import OMAStatements.S_mo_164689_c2

open OMA.S_mo_164689_c2 Filter Real Finset

private theorem sumInv (N : ℕ) :
    ∑ q ∈ Icc 1 N, (√(q : ℝ))⁻¹ ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have h : 0 < √((n : ℝ) + 1) := by positivity
    have hs : (√((n : ℝ) + 1))⁻¹ ≤ 2 * (√((n : ℝ) + 1) - √(n : ℝ)) := by
      rw [inv_le_iff_one_le_mul₀ h]
      nlinarith [sq_sqrt (show (0 : ℝ) ≤ n by positivity),
        sq_sqrt (show (0 : ℝ) ≤ n + 1 by positivity),
        sq_nonneg (√((n : ℝ) + 1) - √(n : ℝ))]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_164689_c2.main := by
  intro hm ε A he he1 hA
  let d := ε / 8
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨C, hc, hM⟩ := hm d hd
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (isLittleO_log_rpow_rpow_atTop A (show 0 < ε / 4 by positivity)).bound
      (show 0 < (2 * C)⁻¹ by positivity)] with x hx hl
  have hx0 : 0 < x := by linarith
  have hp := Real.log_pos hx
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp A),
    abs_of_pos (Real.rpow_pos_of_pos hx0 (ε / 4))] at hl
  intro N hN a ha
  let B := C * x ^ (1/2 + d) * x ^ d
  have hb : 0 < B := by unfold B; positivity
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hp A)).2
  have hsum : (∑ q ∈ Icc 1 N, err x q (a q)) ≤ B * (2 * √(N : ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sumInv N) hb.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨hq1,hqn⟩ := Finset.mem_Icc.mp hq
    have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have ht : (q : ℝ) ≤ x ^ (1 - ε) := le_trans (by exact_mod_cast hqn) hN
    have hqx : (q : ℝ) ≤ x := ht.trans (Real.rpow_le_self_of_one_le hx.le (by linarith))
    have hr : (q : ℝ) ^ (1 + d) < x := by
      refine lt_of_le_of_lt (Real.rpow_le_rpow hq0.le ht (by positivity)) ?_
      rw [← Real.rpow_mul hx0.le]
      apply Real.rpow_lt_self_of_one_lt hx
      unfold d
      nlinarith [sq_nonneg ε]
    refine (hM x q (a q) (by omega) (ha q hq) hr).trans ?_
    rw [Real.rpow_add hq0, neg_div, Real.rpow_neg hq0.le, ← Real.sqrt_eq_rpow]
    unfold B
    rw [mul_comm (√(q : ℝ))⁻¹, ← mul_assoc]
    gcongr
  calc
    _ ≤ B * (2 * √(x ^ (1 - ε))) * ((2 * C)⁻¹ * x ^ (ε / 4)) := by
      apply mul_le_mul _ hl (by positivity) (by positivity)
      exact hsum.trans (by gcongr)
    _ = x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      unfold B
      have hpow : x ^ (1/2 + d) * x ^ d * x ^ ((1 - ε) * (1/2)) * x ^ (ε / 4) = x := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        unfold d
        convert Real.rpow_one x using 2
        ring
      refine Eq.trans ?_ hpow
      field_simp
      <;> ring
