import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R5
import Mathlib

/-
Proof of `WeighingMatrix.weighing_matrix_conjecture.R5.H1`: Paley Type-I (1933) skew-Hadamard
and Hadamard construction for all primes `p ≡ 3 (mod 4)` and all multiples `(p + 1) ∣ 4 * m`,
producing both `W(4 * m, p)` and `W(4 * m, p + 1)`.
-/

open WeighingMatrix Matrix OMA.R_WeighingMatrix_weighing_matrix_conjecture_R5

theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R5.H1 := by
  intro m w _hm _hw ⟨p, hp, hp4, hdvd, hw_cases⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hneg1 : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, ZMod.card]
    simp [hp4]
  let S : Matrix (Option (ZMod p)) (Option (ZMod p)) ℤ := fun i j =>
    match i, j with
    | none, none => 0
    | none, some _ => 1
    | some _, none => -1
    | some x, some y => quadraticChar (ZMod p) (x - y)
  have hS_ent : ∀ i j, S i j = -1 ∨ S i j = 0 ∨ S i j = 1 := by
    intro i j
    cases i <;> cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · rename_i x y
      by_cases hxy : x - y = 0
      · simp [S, hxy]
      · have hsq := quadraticChar_sq_one (F := ZMod p) hxy
        have h1 : quadraticChar (ZMod p) (x - y) = -1 ∨ quadraticChar (ZMod p) (x - y) = 1 := by
          have : (quadraticChar (ZMod p) (x - y) - 1) * (quadraticChar (ZMod p) (x - y) + 1) = 0 := by
            linarith
          rcases mul_eq_zero.mp this with h | h
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
        rcases h1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  have hS_skew : S.transpose = -S := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    cases i <;> cases j
    · simp [S]
    · simp [S]
    · simp [S]
    · rename_i x y
      dsimp only [S]
      have hsub : y - x = (-1) * (x - y) := by ring
      rw [hsub, map_mul, hneg1]
      ring
  have hS_gram : S * S.transpose = (p : ℤ) • 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_option]
    simp only [Matrix.transpose_apply]
    cases i <;> cases j
    · simp [S]
    · rename_i y
      simp only [S, zero_mul, zero_add, one_mul,
        Matrix.one_apply_ne (by simp : (none : Option (ZMod p)) ≠ some y), mul_zero]
      have hsum : ∑ t : ZMod p, quadraticChar (ZMod p) (y - t) =
          ∑ u : ZMod p, quadraticChar (ZMod p) u :=
        Equiv.sum_comp (Equiv.subLeft y) (fun u => quadraticChar (ZMod p) u)
      rw [hsum, quadraticChar_sum_zero hchar]
    · rename_i x
      simp only [S, mul_zero, zero_add, mul_one,
        Matrix.one_apply_ne (by simp : some x ≠ (none : Option (ZMod p)))]
      have hsum : ∑ t : ZMod p, quadraticChar (ZMod p) (x - t) =
          ∑ u : ZMod p, quadraticChar (ZMod p) u :=
        Equiv.sum_comp (Equiv.subLeft x) (fun u => quadraticChar (ZMod p) u)
      rw [hsum, quadraticChar_sum_zero hchar]
    · rename_i x y
      dsimp only [S]
      rw [paley_corr hp2 x y]
      by_cases hxy : x = y
      · subst hxy
        simp
      · simp [hxy]
  have e_card : Fintype.card (Option (ZMod p)) = p + 1 := by
    simp [Fintype.card_option, ZMod.card]
  let e' : Fin (p + 1) ≃ Option (ZMod p) :=
    (finCongr e_card.symm).trans (Fintype.equivFin (Option (ZMod p))).symm
  rcases hw_cases with rfl | rfl
  · exact blockRepeat_of_dvd hdvd (pack_iso e' S hS_ent hS_gram)
  · exact blockRepeat_of_dvd hdvd (weighing_succ_of_skew e' hS_ent hS_skew hS_gram)
