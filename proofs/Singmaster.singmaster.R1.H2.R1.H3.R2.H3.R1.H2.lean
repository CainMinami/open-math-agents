import OMAReductions.R_Singmaster_singmaster_R1_H2_R1_H3_R2_H3_R1

-- Credit: @Qwert-ly
/-!
# Comparing powers of the logarithm

Once the smaller power is at least one, it absorbs the constant term.
The remaining factor with exponent `b - a` eventually exceeds the resulting coefficient.
-/

open Filter Real

theorem OMA.solution : OMA.R_Singmaster_singmaster_R1_H2_R1_H3_R2_H3_R1.H2 := by
  intro a b ha hab C D
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => log (n : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp hlog
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hlog.eventually (eventually_ge_atTop 1)).and
      (hpow.eventually (eventually_gt_atTop (C + max D 0))))
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨h₁, h₂⟩ := hN n hn
  have hbase : 1 ≤ log (n : ℝ) ^ a := Real.one_le_rpow h₁ ha.le
  have hD : D ≤ max D 0 * log (n : ℝ) ^ a :=
    (le_max_left D 0).trans (le_mul_of_one_le_right (le_max_right D 0) hbase)
  calc
    C * log (n : ℝ) ^ a + D ≤ C * log (n : ℝ) ^ a + max D 0 * log (n : ℝ) ^ a :=
      add_le_add le_rfl hD
    _ = (C + max D 0) * log (n : ℝ) ^ a := (add_mul _ _ _).symm
    _ < log (n : ℝ) ^ (b - a) * log (n : ℝ) ^ a :=
      mul_lt_mul_of_pos_right h₂ (zero_lt_one.trans_le hbase)
    _ = log (n : ℝ) ^ b := by
      rw [← Real.rpow_add (zero_lt_one.trans_le h₁), sub_add_cancel]
