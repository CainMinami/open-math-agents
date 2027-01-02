import OMAStatements.S_oeis_a034917_c2

open OMA.S_oeis_a034917_c2

private def witness : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, -1, 1; -1, 1, 1; 1, 1, 1]

private theorem valid : Adm 3 witness := by
  constructor
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 2000000 in
private theorem lower (M : Matrix (Fin 3) (Fin 3) ℤ) (h : Adm 3 M) :
    -4 ≤ M.det := by
  rw [Matrix.det_fin_three, h.1 1 0 0 1 rfl, h.1 2 0 0 2 rfl,
      h.1 1 1 0 2 rfl, h.1 2 1 1 2 rfl]
  rcases h.2 0 0 with ha | ha | ha <;>
    rcases h.2 0 1 with hb | hb | hb <;>
    rcases h.2 0 2 with hc | hc | hc <;>
    rcases h.2 1 2 with hd | hd | hd <;>
    rcases h.2 2 2 with he | he | he <;>
    rw [ha, hb, hc, hd, he] <;> decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a034917_c2.main) := by
  intro h
  have hw : witness.det = -4 := by
    rw [Matrix.det_fin_three]
    decide
  have hm : IsLeast {d : ℤ | ∃ M, Adm 3 M ∧ M.det = d} witness.det := by
    refine ⟨⟨witness, valid, rfl⟩, ?_⟩
    rintro d ⟨M, hM, rfl⟩
    rw [hw]
    exact lower M hM
  have he : witness.det = -a 3 := by
    unfold a
    rw [neg_neg]
    exact hm.csInf_eq.symm
  exact h.1.1 3 (by decide) witness valid he 0 0 rfl
