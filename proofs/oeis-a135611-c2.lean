import OMAStatements.S_oeis_a135611_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a135611_c2.main := by
  dsimp only
  have a : 1.41421356237309504880168872 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have b : Real.sqrt 2 < 1.41421356237309504880168873 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have c : 1.73205080756887729352744634 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have d : Real.sqrt 3 < 1.73205080756887729352744635 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  exact ⟨⟨by linarith only [a, c], by linarith only [b, d]⟩,
    ⟨by linarith only [a, c, Real.pi_lt_d20], by linarith only [b, d, Real.pi_gt_d20]⟩⟩
