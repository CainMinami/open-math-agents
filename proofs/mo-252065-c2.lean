import OMAStatements.S_mo_252065_c2

open OMA.S_mo_252065_c2

private lemma eq_of_isOrtho_and_finrank {k : ℕ}
    {U A B : Submodule ℝ (EuclideanSpace ℝ (Fin k))}
    (hU : k ≤ Module.finrank ℝ U + 1)
    (hA : 1 ≤ Module.finrank ℝ A) (hB : 1 ≤ Module.finrank ℝ B)
    (hUA : U.IsOrtho A) (hUB : U.IsOrtho B) : A = B := by
  have hsum : Module.finrank ℝ U + Module.finrank ℝ Uᗮ = k := by
    have := Submodule.finrank_add_finrank_orthogonal U
    simpa [finrank_euclideanSpace_fin] using this
  have hUperp : Module.finrank ℝ Uᗮ ≤ 1 := by omega
  have hAle : A ≤ Uᗮ := Submodule.isOrtho_iff_le.mp hUA.symm
  have hBle : B ≤ Uᗮ := Submodule.isOrtho_iff_le.mp hUB.symm
  have hAeq : A = Uᗮ := Submodule.eq_of_le_of_finrank_le hAle (by omega)
  have hBeq : B = Uᗮ := Submodule.eq_of_le_of_finrank_le hBle (by omega)
  exact hAeq.trans hBeq.symm

private lemma row_witness (i : Fin 4) :
    ∃ j₁ j₂ i' : Fin 4, M i j₁ = 0 ∧ M i j₂ = 0 ∧ M i' j₁ = 0 ∧ M i' j₂ ≠ 0 := by
  fin_cases i
  · exact ⟨1, 2, 1, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 3, 0, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 3, 2, by decide, by decide, by decide, by decide⟩

private lemma col_witness (j : Fin 4) :
    ∃ i₁ i₂ j' : Fin 4, M i₁ j = 0 ∧ M i₂ j = 0 ∧ M i₁ j' = 0 ∧ M i₂ j' ≠ 0 := by
  fin_cases j
  · exact ⟨2, 3, 2, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 3, 1, by decide, by decide, by decide, by decide⟩

theorem OMA.solution : type_of% @OMA.S_mo_252065_c2.main := by
  intro k S T hS hT hM
  constructor
  · intro i
    by_contra hlt
    have hge : k ≤ Module.finrank ℝ (S i) + 1 := by omega
    obtain ⟨j₁, j₂, i', h1, h2, h3, h4⟩ := row_witness i
    have heq : T j₁ = T j₂ :=
      eq_of_isOrtho_and_finrank hge (hT j₁) (hT j₂) ((hM i j₁).mp h1) ((hM i j₂).mp h2)
    have hortho : (S i').IsOrtho (T j₂) := heq ▸ (hM i' j₁).mp h3
    exact h4 ((hM i' j₂).mpr hortho)
  · intro j
    by_contra hlt
    have hge : k ≤ Module.finrank ℝ (T j) + 1 := by omega
    obtain ⟨i₁, i₂, j', h1, h2, h3, h4⟩ := col_witness j
    have heq : S i₁ = S i₂ :=
      eq_of_isOrtho_and_finrank hge (hS i₁) (hS i₂) ((hM i₁ j).mp h1).symm ((hM i₂ j).mp h2).symm
    have hortho : (S i₂).IsOrtho (T j') := heq ▸ (hM i₁ j').mp h3
    exact h4 ((hM i₂ j').mpr hortho)
