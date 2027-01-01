import OMAStatements.S_mo_368780_c2
open OMA.S_mo_368780_c2 Matrix Filter

private def diag2 (a b : ℝ) : Mat 2 2 := !![a, 0; 0, b]

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368780_c2.main) := by
  intro h
  have hs : step (diag2 1 2) 4 5 (diag2 2 1) (diag2 (1/4) (1/4)) (diag2 2 1) := by
    refine ⟨diag2 (1/8) (1/8), diag2 16 4, ?_, ?_, ?_, ?_, ?_, 2, by norm_num,
      ?_, ?_, Or.inr ?_⟩
    all_goals
      first
      | (ext i j <;> fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;> norm_num [diag2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply])
      | norm_num [OMA.S_mo_368780_c2.sq, diag2, Fin.sum_univ_two]
  obtain ⟨r, hr, hb⟩ := h 2 2 (diag2 1 2) 4 5 (by norm_num) (by norm_num)
    (fun _ => diag2 2 1) (fun _ => diag2 (1/4) (1/4))
    (by norm_num [OMA.S_mo_368780_c2.sq, diag2, Fin.sum_univ_two]) (fun _ => hs)
  obtain ⟨k, hk⟩ := (hr.eventually (gt_mem_nhds (show (0 : ℝ) < 1/20 by norm_num))).exists
  have he := (hb k).2 (diag2 (8/5) (3/2)) (diag2 (1/4) (1/4))
    (by norm_num [OMA.S_mo_368780_c2.sq, diag2, Fin.sum_univ_two])
  simp only [cost, OMA.S_mo_368780_c2.sq, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at he
  norm_num [cost, OMA.S_mo_368780_c2.sq, diag2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at he
  change r k < 1/20 at hk
  linarith
