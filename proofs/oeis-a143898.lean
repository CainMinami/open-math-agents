import OMAStatements.S_oeis_a143898

-- With K = logb 95 1151, logs of 1151^3 < 95^5 and 1129^3 95^5 < 1151^3 94^5 give 1129 < 94^K,
-- so the interval (94^K, 95^K) = (94^K, 1151) lies in the prime gap (1129, 1151).
open Real OMA.S_oeis_a143898 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a143898.main) := fun h => by
  obtain ⟨p, hp, h1, h2⟩ := h.1 94 (by simp)
  have a := log_lt_log (by simp) (show (1129:ℝ)^42 < 94^65 by norm_num)
  have b := log_lt_log (by simp) (show (95:ℝ)^65 < 1151^42 by norm_num)
  simp at a b
  norm_num at h1
  have : (1129:ℝ) < p := by
    refine lt_trans ?_ h1
    refine lt_rpow_of_log_lt (by simp) ?_
    field_simp
    nlinarith [(by positivity : 0 < log 94), (by positivity : 0 < log 95)]
  norm_num [log_div_log] at h2 this
  interval_cases p <;> norm_num at hp
