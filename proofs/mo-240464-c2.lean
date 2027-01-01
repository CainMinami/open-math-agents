import OMAStatements.S_mo_240464_c2

open OMA.S_mo_240464_c2

private def sample (t : ℝ) : Matrix (Fin 4) (Fin 10) ℝ :=
  Matrix.of fun i j => (if i = 0 then t else 1) + if i.val = j.val then 1 else 0

private theorem valid (t : ℝ) (ht : 0 < t) : Admissible (sample t) := by
  constructor
  · intro i j
    simp only [sample, Matrix.of_apply]
    split_ifs <;> positivity
  intro x h i
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  have e := h 4
  norm_num [sample, Fin.sum_univ_succ] at a b c d e
  fin_cases i <;> simp <;> linarith!

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240464_c2.main) := by
  intro H
  obtain ⟨K, choose, good⟩ := H 4 10 (by decide) (by decide)
  let t := 2 * |K| + 1
  have ht : 0 < t := by unfold t; positivity
  let A : Fin 4 → Matrix (Fin 4) (Fin 10) ℝ := fun _ => sample t
  obtain ⟨hk, s, hs, bounds⟩ := good A (fun _ => valid t ht)
  have lo := (bounds ![0,1,0,0]).1
  have hi := (bounds ![1,0,0,0]).2
  simp [Fin.sum_univ_succ, A] at lo hi
  have small (j : Fin 10) : sample t 1 j ^ 2 ≤ 4 := by
    simp only [sample, Matrix.of_apply, show (1 : Fin 4) ≠ 0 by decide, if_false]
    split <;> norm_num
  have large (j : Fin 10) : t ^ 2 ≤ sample t 0 j ^ 2 := by
    simp only [sample, Matrix.of_apply, if_true]
    split <;> nlinarith
  have u : s ≤ 16 := by
    linarith [small (choose A 0), small (choose A 1), small (choose A 2), small (choose A 3)]
  have v : 4 * t ^ 2 ≤ K ^ 2 * s := by
    linarith [large (choose A 0), large (choose A 1), large (choose A 2), large (choose A 3)]
  unfold t at v
  rw [abs_of_pos hk] at v
  nlinarith [mul_le_mul_of_nonneg_left u (sq_nonneg K)]
