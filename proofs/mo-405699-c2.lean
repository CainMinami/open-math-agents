import OMAStatements.S_mo_405699_c2

open Filter OMA.S_mo_405699_c2

theorem OMA.solution : type_of% @OMA.S_mo_405699_c2.main := by
  intro s hs z
  simp only [leRoyType, one_mul, Real.Gamma_nat_eq_factorial]
  apply Summable.hasSum
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  have ht : Tendsto (fun n : ℕ => ((↑(n + 1) : ℝ) ^ s)) atTop atTop :=
    (tendsto_rpow_atTop hs).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  filter_upwards [(ht.const_div_atTop ‖z‖).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
  change ‖z‖ / (↑(n + 1) : ℝ) ^ s < 1 / 2 at hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
  rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
    Complex.ofReal_mul, pow_succ', mul_div_mul_comm, norm_mul, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
