import OMAStatements.S_mo_508524_c2

open Real

theorem OMA.solution : type_of% @OMA.S_mo_508524_c2.main := by
  intro h m hm a b ε hε
  have hm' : (m : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hm)
  have hd := (dense_addSubgroupClosure_pair_iff
    (a := eulerMascheroniConstant * m) (b := (m : ℝ))).2 (by
      rw [mul_div_cancel_right₀ _ hm']
      exact h)
  let t : ℝ := b - a * eulerMascheroniConstant
  obtain ⟨z, hz, hl, hu⟩ := hd.exists_between (show t < t + ε from lt_add_of_pos_right _ hε)
  obtain ⟨u, v, rfl⟩ := AddSubgroup.mem_closure_pair.mp hz
  refine ⟨a + m * u, b - m * v, ⟨u, by ring⟩, ⟨-v, by ring⟩, ?_⟩
  simp only [zsmul_eq_mul, t] at hl hu
  push_cast
  constructor
  · linarith only [hl]
  · linarith only [hu]
