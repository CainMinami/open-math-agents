import OMAStatements.S_oeis_a005310_c2

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a005310_c2.main := by
  intro a _ _ _ _ _ h5 h6 h7 _ heq
  have h := congrArg (PowerSeries.coeff 7) heq
  simp only [mul_assoc, sub_mul, add_mul, neg_mul, one_mul] at h
  simp only [map_add, map_sub, map_neg, coeff_C_mul] at h
  norm_num [coeff_X_pow, coeff_X, coeff_one, coeff_mk, h5, h6, h7] at h
