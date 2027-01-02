import OMAReductions.R_OeisA69191_conjecture_1_R2_H1_R1_H2_R1
import Mathlib

/-! Decompose the odd characteristic polynomial and exhibit the forced zero root. -/

open Matrix Polynomial OeisA69191

private theorem change_corner {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (z : ℚ) :
    (A - Matrix.single 0 0 z).charpoly =
      A.charpoly + C z * (A.submatrix Fin.succ Fin.succ).charpoly := by
  let B := A - Matrix.single 0 0 z
  have hminor (j : Fin (n+1)) :
      B.charmatrix.submatrix Fin.succ j.succAbove =
      A.charmatrix.submatrix Fin.succ j.succAbove := by
    apply Matrix.ext
    intro i k
    simp [B, Matrix.charmatrix_apply, Ne.symm (Fin.succ_ne_zero i)]
  have hsub : A.charmatrix.submatrix Fin.succ Fin.succ =
      (A.submatrix Fin.succ Fin.succ).charmatrix := by
    apply Matrix.ext
    intro i j
    simp [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  have hhead : B.charmatrix 0 0 = A.charmatrix 0 0 + C z := by
    simp [B]
    ring
  have htail (j : Fin n) : B.charmatrix 0 j.succ = A.charmatrix 0 j.succ := by
    simp [B, Ne.symm (Fin.succ_ne_zero j)]
  change B.charmatrix.det = A.charmatrix.det + C z * (A.submatrix Fin.succ Fin.succ).charmatrix.det
  rw [Matrix.det_succ_row_zero B.charmatrix, Matrix.det_succ_row_zero A.charmatrix,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [hminor, hhead, htail]
  simp only [Fin.succAbove_zero, hsub, Fin.val_zero, pow_zero, one_mul]
  ring

theorem OMA.solution : OMA.R_OeisA69191_conjecture_1_R2_H1_R1_H2_R1.H1 := by
  intro m
  let n := 2*m
  let A := primeMatrix ℚ (n+1)
  let D := Matrix.diagonal (fun i : Fin (n+1) => if i.val % 2 = 0 then (1:ℚ) else -1)
  have hD : D * D = 1 := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    refine Eq.trans ?_ Matrix.diagonal_one
    congr 1
    funext i
    split <;> norm_num
  have hs : D * (-A) * D = A - Matrix.single 0 0 2 := by
    ext i j
    simp only [D, A, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply,
      Matrix.sub_apply, Matrix.single_apply, primeMatrix]
    by_cases h : (0 : Fin (n+1)) = i ∧ 0 = j
    · obtain ⟨rfl,rfl⟩ := h
      norm_num
    rw [if_neg h]
    by_cases hp : (i.val + j.val + 2).Prime
    · have ht := hp.eq_two_or_odd
      have hn : i.val ≠ 0 ∨ j.val ≠ 0 := by
        by_contra! he
        exact h ⟨Fin.ext he.1.symm, Fin.ext he.2.symm⟩
      simp only [if_pos hp, sub_zero]
      split <;> split <;> norm_num <;> omega
    · simp [hp]
  let B := A - Matrix.single 0 0 1
  let T := A.submatrix Fin.succ Fin.succ
  have hb : B.charpoly = A.charpoly + T.charpoly := by
    simpa only [map_one, one_mul, B, T] using change_corner A 1
  have ha : (-A).charpoly = A.charpoly + 2 * T.charpoly := by
    have he : (-A).charpoly = (A - Matrix.single 0 0 2).charpoly := by
      rw [← hs, Matrix.charpoly_mul_comm (D * -A) D, ← Matrix.mul_assoc,
        hD, Matrix.one_mul]
    rw [he, change_corner, map_ofNat]
  change A.charpoly = B.charpoly - T.charpoly ∧
    (-A).charpoly = B.charpoly + T.charpoly ∧ B.charpoly.coeff 0 = 0
  refine ⟨by rw [hb, add_sub_cancel_right], by rw [ha, hb]; ring, ?_⟩
  have hr := OMA.R_OeisA69191_conjecture_1_R2_H1_R1.reflected_charpoly A
  unfold n at hr
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at hr
  have hv := congrArg (Polynomial.eval 0) hr
  rw [ha] at hv
  simp only [eval_comp, eval_neg, eval_X, neg_zero, eval_mul, eval_one,
    eval_add, eval_ofNat] at hv
  rw [hb, coeff_zero_eq_eval_zero, eval_add]
  linarith
