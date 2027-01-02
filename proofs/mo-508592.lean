import OMAStatements.S_mo_508592
-- Credit: @LordMike. Shortened from the proof by @lucasfreund2-cmd.
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
Disproof of `mo-508592`: A centralizer coset and distinct eigenvalues.

Counterexample for `n = 4`: `A = I + N` with `N` the superdiagonal shift, `B = I + E_{2,1}`.

1. If `P A P⁻¹` and `P B P⁻¹` are upper triangular, then the first two columns of `Q = P⁻¹` are
   multiples of `e_0`, contradicting invertibility.
2. If `C` commutes with `A`, then `M = C * B` has `M e_0 = a e_0` and `e_3^T M = a e_3^T` with
   `a = C 0 0`. Since `e_3^T e_0 = 0`, `M` cannot be diagonalizable with distinct eigenvalues.
-/

private lemma jordan_tail {b c d t : ℂ} (h1 : b + c = b * t) (h2 : c + d = c * t)
    (h3 : d = d * t) : c = 0 ∧ d = 0 ∧ ∀ a : ℂ, a + b = a * t → b = 0 := by
  rcases eq_or_ne t 1 with rfl | ht <;> grind

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508592.main) := by
  intro h
  obtain ⟨A, hA⟩ : IsUnit (!![1, 1, 0, 0; 0, 1, 1, 0; 0, 0, 1, 1; 0, 0, 0, 1] :
      Matrix (Fin 4) (Fin 4) ℂ) := (Matrix.isUnit_iff_isUnit_det _).2 (by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ])
  obtain ⟨B, hB⟩ : IsUnit (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1] :
      Matrix (Fin 4) (Fin 4) ℂ) := (Matrix.isUnit_iff_isUnit_det _).2 (by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ])
  obtain ⟨C, hc, P, d, hd, hD⟩ := h 4 (by decide) A B (by
    rintro ⟨P, hU, hV⟩
    have key : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, (P.val * X * P⁻¹.val).IsUpperTriangular →
        ∃ U : Matrix (Fin 4) (Fin 4) ℂ, (∀ i j : Fin 4, j < i → U i j = 0) ∧
          X * P⁻¹.val = P⁻¹.val * U := fun X h => ⟨_, h, by simp [mul_assoc]⟩
    obtain ⟨U, hU, a⟩ := key _ hU
    obtain ⟨V, hV, b⟩ := key _ hV
    have a := congrFun₂ a
    replace b := congrFun₂ b 2 1
    have a00 := a 0 0
    have a10 := a 1 0
    have a20 := a 2 0
    have a30 := a 3 0
    have a11 := a 1 1
    have a21 := a 2 1
    have a31 := a 3 1
    simp [hA, hB, Matrix.mul_apply, Fin.sum_univ_four, hU, hV] at a00 a10 a20 a30 a11 a21 a31 b
    obtain ⟨h20, h30, h10⟩ := jordan_tail a10 a20 a30
    replace h10 := h10 _ a00
    simp [h10, h20, h30] at a11 a21 a31
    obtain ⟨h21, h31, -⟩ := jordan_tail a11 a21 a31
    simp [h20, h21] at b
    have p00 := congrFun₂ P.mul_inv 0 0
    have p10 := congrFun₂ P.mul_inv 1 0
    have p11 := congrFun₂ P.mul_inv 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_four, h10, h20, h30, h21, h31, b] at p00 p10 p11
    rcases p10 with h | h <;> simp [h] at p00 p11)
  have e := congrFun₂ hc.eq
  have c00 := e 0 0
  have c10 := e 1 0
  have c20 := e 2 0
  have c32 := e 3 2
  have c33 := e 3 3
  have c01 := e 0 1
  have c12 := e 1 2
  have c23 := e 2 3
  simp [hA, Matrix.mul_apply, Fin.sum_univ_four] at c00 c10 c20 c32 c33 c01 c12 c23
  have e33 : C.val 3 3 = C.val 0 0 := by grind
  have m0 : ∀ x, (C.val * B.val) x 0 = if x = 0 then C.val 0 0 else 0 := by
    intro x
    fin_cases x <;> simp [hB, Matrix.mul_apply, Fin.sum_univ_four, c00, c10, c20]
  have m3 : ∀ x, (C.val * B.val) 3 x = if x = 3 then C.val 0 0 else 0 := by
    intro x
    fin_cases x <;> simp [hB, Matrix.mul_apply, Fin.sum_univ_four, c20, c32, c33, e33]
  have hP (k) : (d k - C.val 0 0) * P.val k 0 = 0 := by
    have := congrFun₂ (show P.val * (C.val * B.val) = Matrix.diagonal d * P.val by
      simp [← hD, mul_assoc]) k 0
    rw [Matrix.diagonal_mul, Matrix.mul_apply] at this
    simp [m0] at this
    grind
  have hQ (k) : P⁻¹.val 3 k * (d k - C.val 0 0) = 0 := by
    have := congrFun₂ (show C.val * B.val * P⁻¹.val = P⁻¹.val * Matrix.diagonal d by
      simp [← hD, mul_assoc]) 3 k
    rw [Matrix.mul_diagonal, Matrix.mul_apply] at this
    simp [m3] at this ⊢
    grind
  have ex (r c) (h : ∑ x, P⁻¹.val r x * P.val x c ≠ 0) := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, hi⟩ := ex 0 0 (by simp [← Matrix.mul_apply])
  obtain ⟨j, -, hj⟩ := ex 3 3 (by simp [← Matrix.mul_apply])
  have di := sub_eq_zero.1 ((mul_eq_zero.1 (hP i)).resolve_right (right_ne_zero_of_mul hi))
  have dj := sub_eq_zero.1 ((mul_eq_zero.1 (hQ j)).resolve_left (left_ne_zero_of_mul hj))
  obtain rfl := hd (di.trans dj.symm)
  have h30 := congrFun₂ P.inv_mul 3 0
  rw [Matrix.mul_apply, Fintype.sum_eq_single i fun k hk => ?_] at h30
  · exact mul_ne_zero (left_ne_zero_of_mul hj) (right_ne_zero_of_mul hi) (by simpa using h30)
  · rw [(mul_eq_zero.1 (hP k)).resolve_left (sub_ne_zero.2 fun e => hk (hd (e.trans di.symm))),
      mul_zero]
