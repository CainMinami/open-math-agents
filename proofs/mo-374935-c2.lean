import OMAStatements.S_mo_374935_c2

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_374935_c2.main := by
  intro q hq
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  let b := (q : ℝ)⁻¹
  have hb : 0 < b := inv_pos.mpr hp
  let k := fun x : ℝ => (1 + (b * x) ^ 2)⁻¹
  have hk : Integrable k := by
    exact (integrable_inv_one_add_sq.comp_mul_left' hb.ne').congr (by simp [k])
  refine ⟨hk.toL1 k, ?_, ?_⟩
  · filter_upwards [hk.coeFn_toL1] with x hx
    rw [hx, div_eq_inv_mul]
  rw [L1.norm_eq_integral_norm]
  calc
    _ = ∫ x, k x := by
      apply integral_congr_ae
      filter_upwards [hk.coeFn_toL1] with x hx
      rw [hx, Real.norm_eq_abs, abs_of_pos (show 0 < k x by unfold k; positivity)]
    _ = Real.pi / |b| := by
      unfold k
      rw [Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) b, integral_univ_inv_one_add_sq]
      simp [div_eq_inv_mul]
    _ = _ := by rw [abs_of_pos hb, show b = (q : ℝ)⁻¹ from rfl, div_inv_eq_mul, mul_comm]
