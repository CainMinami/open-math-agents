import OMAStatements.S_mo_325231_c2
open OMA.S_mo_325231_c2 Matrix Complex
open scoped Kronecker

private theorem pauliFrame : frame P := by
  constructor
  · intro i
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | skip
    all_goals
      ext a b
      fin_cases a <;> fin_cases b <;> simp [P]

private theorem coeff : cartan 0 1 2 = 2 * I := by
  simp [cartan, trace, P, Fin.sum_univ_two]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_325231_c2.main := by
  refine ⟨pauliFrame, coeff, ?_, ?_⟩
  · intro A _ _ X Y Z
    ext a b
    simp [kostant, Fin.sum_univ_succ, coeff]
    fin_cases a <;> fin_cases b <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
  · intro J S _ _ G h
    obtain ⟨hs, ha⟩ := pauliFrame
    constructor
    · rintro (_ | (_ | i)) <;>
        simp only [extend, ← mul_kronecker_mul, hs, h.1, one_mul, one_kronecker_one]
    · rintro (_ | (_ | i)) (_ | (_ | j)) ne <;> simp at ne
      all_goals
        simp only [extend, ← mul_kronecker_mul, one_mul, mul_one, hs,
          ← add_kronecker, ← kronecker_add, ha _ _ (by decide : (0 : Fin 3) ≠ 1),
          ha _ _ (by decide : (1 : Fin 3) ≠ 0), ha _ _ (by decide : (0 : Fin 3) ≠ 2),
          ha _ _ (by decide : (2 : Fin 3) ≠ 0), ha _ _ (by decide : (1 : Fin 3) ≠ 2),
          ha _ _ (by decide : (2 : Fin 3) ≠ 1), zero_kronecker]
      rw [h.2 i j ne, kronecker_zero]
