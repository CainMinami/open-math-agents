import OMAStatements.S_mo_319506_c2

open OMA.S_mo_319506_c2

/- 沿任意参数曲线拉回 d(sin(Ny))，所得积分只依赖端点。 -/
private noncomputable def testForm (N : ℝ) : Form :=
  (fun _ => 0, fun p => Real.cos (N * p.2) * N)

private theorem endpointBound (N : ℝ) (γ : Arc) :
    |lineIntegral γ (testForm N)| ≤ 2 := by
  have hy : ContinuousOn γ.y (Set.Icc 0 1) :=
    fun t ht => (γ.dy t ht).continuousAt.continuousWithinAt
  have h :
      lineIntegral γ (testForm N) =
        Real.sin (N * γ.y 1) - Real.sin (N * γ.y 0) := by
    simp only [lineIntegral, testForm, zero_mul, zero_add, mul_assoc]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.sin (N * γ.y t))
    · intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact ((γ.dy t ht).hasDerivAt.const_mul N).sin
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact (Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hy)).mul
        (continuousOn_const.mul γ.cy)
  rw [h]
  exact (abs_sub _ _).trans (by
    linarith [Real.abs_sin_le_one (N * γ.y 1), Real.abs_sin_le_one (N * γ.y 0)])

theorem OMA.solution : type_of% @OMA.S_mo_319506_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ α _
    simp only [lineIntegral, hodge, normalCurrent, neg_mul, mul_neg, add_comm]
  · intro α _ B hB
    have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖-α.2 (t, 0)‖ ≤ B := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_neg, Real.norm_eq_abs]
      exact hB t ⟨ht.1.le, ht.2⟩
    simpa [normalCurrent, OMA.S_mo_319506_c2.segment] using
      intervalIntegral.norm_integral_le_of_norm_le_const hb
  · rintro ⟨m, γ, w, repr⟩
    let M := ∑ i, |w i| * 2
    let N := M + 1
    have hs : SmoothForm (testForm N) :=
      ⟨contDiff_const, (contDiff_const.mul contDiff_snd).cos.mul contDiff_const⟩
    have he : lineIntegral OMA.S_mo_319506_c2.segment (hodge (testForm N)) = -N := by
      simp [lineIntegral, OMA.S_mo_319506_c2.segment, hodge, testForm]
    have hn : |N| ≤ M := by
      rw [← abs_neg, ← he, repr _ hs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (endpointBound N (γ i)) (abs_nonneg _)
    have := (le_abs_self N).trans hn
    dsimp [N] at this
    linarith
