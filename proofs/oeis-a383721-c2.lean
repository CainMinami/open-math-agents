import OMAStatements.S_oeis_a383721_c2

open OMA.S_oeis_a383721_c2

private lemma area_sq (x : ℝ) :
    rectangleArea 10001 x ^ 2 =
      2 * (40004 - x) ^ 2 * (2 * x ^ 2 + 16 * 10001 ^ 2) := by
  unfold rectangleArea
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  norm_num

-- Beyond the b-file, take an area one unit below the square at x = n.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a383721_c2.main) := by
  intro h
  have hc : Continuous (rectangleArea 10001) := by
    unfold rectangleArea
    fun_prop
  have hl : rectangleArea 10001 10002 < 1800360017 := by
    have hs := area_sq 10002
    norm_num at hs
    nlinarith
  have hr : 1800360017 < rectangleArea 10001 10001 := by
    have hs := area_sq 10001
    norm_num at hs
    have hp : 0 ≤ rectangleArea 10001 10001 := by
      unfold rectangleArea
      norm_num
      <;> positivity
    nlinarith
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' (show (10001 : ℝ) ≤ 10002 by norm_num)
    hc.continuousOn (show (1800360017 : ℝ) ∈ Set.Icc _ _ from ⟨hl.le, hr.le⟩)
  obtain ⟨ha, hb⟩ := hx
  have ha' : 10001 < x := ha.lt_of_ne (by intro e; subst x; linarith)
  have hb' : x < 10002 := hb.lt_of_ne (by intro e; subst x; linarith)
  obtain ⟨m, _, rfl⟩ := h 10001 (by decide) x (by linarith) (by norm_num; linarith)
    ⟨1800360017, by decide, by norm_num; exact he⟩
  have h₁ : 10001 < m := by exact_mod_cast ha'
  have h₂ : m < 10002 := by exact_mod_cast hb'
  omega
