import OMAStatements.S_mo_419545_c2

open OMA.S_mo_419545_c2

private lemma calcSecond (a : ℝ) :
    second (fun t => a * Real.log (1 + t ^ 2)) = a * 2 := by
  have d (x : ℝ) := (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id' x).pow 2)
  have h : deriv (fun t : ℝ => a * Real.log (1 + t ^ 2)) =
      fun x => a * ((0 + 2 * x) / (1 + x ^ 2)) := by
    funext x
    simpa using (((d x).log (by change 1 + x ^ 2 ≠ 0; positivity)).const_mul a).deriv
  unfold second
  rw [h]
  simpa using ((((hasDerivAt_const (0 : ℝ) (0 : ℝ)).add
    ((hasDerivAt_id' (0 : ℝ)).const_mul 2)).div (d 0) (by norm_num)).const_mul a).deriv

private def weight (v : V) : ℝ := 1 + Complex.normSq v.2.1

theorem OMA.solution : type_of% @OMA.S_mo_419545_c2.main := by
  refine ⟨weight, ?_, ?_, (1,0,0), by simp, (0,1,0), (0,0,1), ?_⟩
  · unfold weight
    simp only [Complex.normSq_apply]
    change ContDiff ℝ ⊤ (fun v : V => 1 + (Complex.reCLM v.2.1 * Complex.reCLM v.2.1 + Complex.imCLM v.2.1 * Complex.imCLM v.2.1))
    fun_prop
  · intro v
    unfold weight
    exact add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)
  · have h1 : second (fun t => Real.log (1 + t ^ 2)) = 2 := by
      simpa using calcSecond 1
    have h0 : second (fun _ => 0) = 0 := by simp [second]
    simp [cOne, ambientDet, lineDet, weight, Complex.normSq_ofReal,
      ← sq, Real.log_pow, h0, h1, calcSecond]
    constructor
    · exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    · exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
