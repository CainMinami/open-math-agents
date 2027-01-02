import OMAStatements.S_oeis_a002414_c2

open PowerSeries OMA.S_oeis_a002414_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a002414_c2.main := by
  have diff (f : PowerSeries ℚ) (n : ℕ) :
      coeff (n + 1) (f * (1 - X)) = coeff (n + 1) f - coeff n f := by
    simp [mul_sub]
  have start (f : PowerSeries ℚ) :
      coeff 0 (f * (1 - X)) = coeff 0 f := by simp
  rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc, pow_succ, ← mul_assoc,
    pow_one, mul_comm X (1 + 5 * X)]
  ext n
  rcases n with _ | _ | _ | _ | n
  all_goals
    simp only [diff, start, coeff_mk, a]
    norm_num
  all_goals rw [show (5 : PowerSeries ℚ) = 1 + 1 + 1 + 1 + 1 by ring]
  all_goals simp
  all_goals ring
