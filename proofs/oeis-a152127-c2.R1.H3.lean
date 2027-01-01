import OMAReductions.R_oeis_a152127_c2_R1

-- Credit: @thatoneguy006 and @perturbedmuffin (note 3420190) for the scaling observation.
open Filter Topology Real

theorem OMA.solution : OMA.R_oeis_a152127_c2_R1.H3 := by
  intro F c hc hf
  have sq : Tendsto (fun n : ℕ => n * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_self n) tendsto_id
  have t := (hf.div (hf.comp sq) hc.ne').const_mul 4
  rw [div_self hc.ne', mul_one] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 2] with n h
  have a : 1 < (n : ℝ) := by exact_mod_cast h
  have b := log_pos a
  dsimp [Function.comp_def]
  simp only [Nat.cast_mul, log_mul (by positivity : (n : ℝ) ≠ 0)
    (by positivity : (n : ℝ) ≠ 0), ← two_mul]
  by_cases z : (F (n*n) : ℝ) = 0
  · simp [z]
  field_simp
  ring
