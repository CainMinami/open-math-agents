import OMAStatements.S_mo_510869_c2

theorem OMA.solution : type_of% @OMA.S_mo_510869_c2.main := by
  -- 将原帖第一组恒等式中的 1587³ 和 1600³ 移到等号另一侧。
  refine ⟨-1587 / 484, 243 / 484, -1600 / 484, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ⟨3105 / 1331, by norm_num⟩, ?_, ?_, ?_⟩
  · rintro ⟨q, h⟩
    linarith [mul_self_nonneg q]
  · rintro ⟨q, h⟩
    rw [← sq] at h
    have hn := congrArg Rat.num h
    rw [Rat.num_pow] at hn
    have hnum : (243 / 484 : ℚ).num = 243 := by decide +kernel
    rw [hnum] at hn
    have hb : q.num ≤ -16 ∨ (-15 ≤ q.num ∧ q.num ≤ 15) ∨ 16 ≤ q.num := by omega
    rcases hb with h₁ | ⟨h₁, h₂⟩ | h₁ <;> nlinarith
  · rintro ⟨q, h⟩
    linarith [mul_self_nonneg q]
