import OMAStatements.S_mo_236533_c2

namespace OMA.S_mo_236533_c2_proof

open Finset Matrix

noncomputable def A : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; 0, 1; (1 / 2 : ℝ), (1 / 2 : ℝ)]

lemma A_nonneg : ∀ i j, 0 ≤ A i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]

lemma A_row_sum : ∀ i, ∑ j, A i j = 1 := by
  intro i; fin_cases i <;> norm_num [A, Fin.sum_univ_two]

lemma A_injective : Function.Injective A := by
  intro i j hij
  have h0 := congrFun hij 0
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [A] at h0)

end OMA.S_mo_236533_c2_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236533_c2.main) := by
  open OMA.S_mo_236533_c2_proof in
  intro h
  rcases h 3 2 (by omega) A A_nonneg A_row_sum A_injective with ⟨X, _, _, hdiag, hstrict⟩
  have h02 : (A * X) 0 2 < (A * X) 0 0 := hstrict 0 2 (by decide)
  have h12 : (A * X) 1 2 < (A * X) 1 1 := hstrict 1 2 (by decide)
  have hd0 : (A * X) 0 0 = (A * X) 2 2 := hdiag 0 2
  have hd1 : (A * X) 1 1 = (A * X) 2 2 := hdiag 1 2
  have havg : (A * X) 2 2 = ((A * X) 0 2 + (A * X) 1 2) / 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, A]
    ring
  linarith
