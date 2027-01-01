import OMAStatements.S_mo_373950_c2

open OMA.S_mo_373950_c2 Polynomial

private theorem spacing (γ k : ℝ) (hg : 0 < γ) (hk : 0 < k) (hlt : k < 1) :
    ∃ d : ℝ, 0 < d ∧ Real.exp (-γ * d^2) = k := by
  have hp := div_pos (neg_pos.mpr (Real.log_neg hk hlt)) hg
  refine ⟨Real.sqrt (-Real.log k / γ), Real.sqrt_pos.2 hp, ?_⟩
  rw [Real.sq_sqrt hp.le, show -γ * (-Real.log k / γ) = Real.log k by
    field_simp, Real.exp_log hk]

private theorem distinctAtoms (d : ℝ) (hd : 0 < d) :
    Function.Injective (![0, d] : Fin 2 → ℝ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hd.ne, hd.ne']

private theorem spectrumFormula (γ d k p q : ℝ) (h : Real.exp (-γ * d^2) = k) :
    (integralMatrix γ ![0, d] ![p, q]).charpoly =
      X^2 - C (p + q) * X + C (p*q*(1-k^2)) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  rw [neg_mul] at h
  simp [Matrix.charmatrix, Matrix.scalar_apply,
    integralMatrix, h]
  <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_373950_c2.main := by
  intro γ hg
  obtain ⟨a, ha, hka⟩ := spacing γ (19/26) hg (by norm_num) (by norm_num)
  obtain ⟨b, hb, hkb⟩ := spacing γ (8/13) hg (by norm_num) (by norm_num)
  refine ⟨![0, a], ![0, b], ![1/2, 1/2], ![1/4, 3/4],
    distinctAtoms a ha, distinctAtoms b hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]
  · rw [spectrumFormula γ a _ _ _ hka, spectrumFormula γ b _ _ _ hkb]
    norm_num
  · rintro ⟨e, he, _⟩
    have h := he 0
    generalize e 0 = i at h
    fin_cases i <;> norm_num at h
