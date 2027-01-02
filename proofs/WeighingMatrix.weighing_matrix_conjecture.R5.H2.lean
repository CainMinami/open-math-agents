import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R5
import Mathlib

/-
Proof of `WeighingMatrix.weighing_matrix_conjecture.R5.H2`: Paley Type-II (1933) symmetric
conference and block-doubling construction for all primes `p ≡ 1 (mod 4)` and all multiples
`2 * (p + 1) ∣ 4 * m`, producing `W(4 * m, w)` for every `w ∈ {p, p + 1, 2 * p, 2 * p + 2}`.
-/

open WeighingMatrix Matrix OMA.R_WeighingMatrix_weighing_matrix_conjecture_R5

theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R5.H2 := by
  intro m w _hm _hw ⟨p, hp, hp4, hdvd, hw_cases⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hneg1 : quadraticChar (ZMod p) (-1) = 1 := by
    have his : IsSquare (-1 : ZMod p) := by
      rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
      omega
    have hne0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have h1 := (quadraticChar_one_iff_isSquare hne0).mpr his
    exact h1
  let C : Matrix (Option (ZMod p)) (Option (ZMod p)) ℤ := fun i j =>
    match i, j with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some x, some y => quadraticChar (ZMod p) (x - y)
  have hC_ent : ∀ i j, C i j = -1 ∨ C i j = 0 ∨ C i j = 1 := by
    intro i j
    cases i <;> cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
    · rename_i x y
      by_cases hxy : x - y = 0
      · simp [C, hxy]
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
  have hC_diag : ∀ i, C i i = 0 := by
    intro i
    cases i <;> simp [C]
  have hC_symm : C.transpose = C := by
    ext i j
    rw [Matrix.transpose_apply]
    cases i <;> cases j
    · simp [C]
    · simp [C]
    · simp [C]
    · rename_i x y
      dsimp only [C]
      have hsub : y - x = (-1) * (x - y) := by ring
      rw [hsub, map_mul, hneg1, one_mul]
  have hC_gram : C * C.transpose = (p : ℤ) • 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_option]
    simp only [Matrix.transpose_apply]
    cases i <;> cases j
    · simp [C]
    · rename_i y
      simp only [C, zero_mul, zero_add, one_mul,
        Matrix.one_apply_ne (by simp : (none : Option (ZMod p)) ≠ some y), mul_zero]
      have hsum : ∑ t : ZMod p, quadraticChar (ZMod p) (y - t) =
          ∑ u : ZMod p, quadraticChar (ZMod p) u :=
        Equiv.sum_comp (Equiv.subLeft y) (fun u => quadraticChar (ZMod p) u)
      rw [hsum, quadraticChar_sum_zero hchar]
    · rename_i x
      simp only [C, mul_zero, zero_add, mul_one,
        Matrix.one_apply_ne (by simp : some x ≠ (none : Option (ZMod p)))]
      have hsum : ∑ t : ZMod p, quadraticChar (ZMod p) (x - t) =
          ∑ u : ZMod p, quadraticChar (ZMod p) u :=
        Equiv.sum_comp (Equiv.subLeft x) (fun u => quadraticChar (ZMod p) u)
      rw [hsum, quadraticChar_sum_zero hchar]
    · rename_i x y
      dsimp only [C]
      rw [paley_corr hp2 x y]
      by_cases hxy : x = y
      · subst hxy
        simp
      · simp [hxy]
  have hC_sq : C * C = (p : ℤ) • 1 := by simpa [hC_symm] using hC_gram
  have e_card : Fintype.card (Option (ZMod p)) = p + 1 := by
    simp [Fintype.card_option, ZMod.card]
  let e1 : Fin (p + 1) ≃ Option (ZMod p) :=
    (finCongr e_card.symm).trans (Fintype.equivFin (Option (ZMod p))).symm
  let e2 : Fin (2 * (p + 1)) ≃ Option (ZMod p) ⊕ Option (ZMod p) :=
    ((finCongr (show 2 * (p + 1) = (p + 1) + (p + 1) by ring)).trans finSumFinEquiv.symm).trans
      (Equiv.sumCongr e1 e1)
  rcases hw_cases with rfl | rfl | rfl | rfl
  · have hCp := pack_iso e1 C hC_ent hC_gram
    exact blockRepeat_of_dvd (dvd_trans ⟨2, by ring⟩ hdvd) hCp
  · let M := Matrix.fromBlocks C (1 : Matrix (Option (ZMod p)) (Option (ZMod p)) ℤ) 1 (-C)
    refine blockRepeat_of_dvd hdvd (pack_iso e2 M ?_ ?_)
    · rintro (i | i) (j | j)
      · exact hC_ent i j
      · by_cases hij : i = j <;> simp [M, hij]
      · by_cases hij : i = j <;> simp [M, hij]
      · rcases hC_ent i j with h | h | h <;> simp [M, h]
    · dsimp [M]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_neg, hC_symm,
        Matrix.fromBlocks_multiply]
      have h11 : C * C + 1 * 1 = ((p + 1 : ℕ) : ℤ) • (1 : Matrix (Option (ZMod p)) _ ℤ) := by
        rw [hC_sq, Matrix.mul_one]
        push_cast
        rw [add_smul, one_smul]
      have h12 : C * 1 + 1 * (-C) = 0 := by simp
      have h21 : 1 * C + (-C) * 1 = 0 := by simp
      have h22 : 1 * 1 + (-C) * (-C) = ((p + 1 : ℕ) : ℤ) • (1 : Matrix (Option (ZMod p)) _ ℤ) := by
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hC_sq, Matrix.mul_one]
        push_cast
        rw [add_smul, one_smul, add_comm]
      rw [h11, h12, h21, h22, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
      push_cast
      rfl
  · let M := Matrix.fromBlocks C C C (-C)
    refine blockRepeat_of_dvd hdvd (pack_iso e2 M ?_ ?_)
    · rintro (i | i) (j | j)
      · exact hC_ent i j
      · exact hC_ent i j
      · exact hC_ent i j
      · rcases hC_ent i j with h | h | h <;> simp [M, h]
    · dsimp [M]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, hC_symm, Matrix.fromBlocks_multiply]
      have h11 : C * C + C * C = ((2 * p : ℕ) : ℤ) • (1 : Matrix (Option (ZMod p)) _ ℤ) := by
        rw [hC_sq]
        push_cast
        rw [two_mul, add_smul]
      have h12 : C * C + C * (-C) = 0 := by simp
      have h21 : C * C + (-C) * C = 0 := by simp
      have h22 : C * C + (-C) * (-C) = ((2 * p : ℕ) : ℤ) • (1 : Matrix (Option (ZMod p)) _ ℤ) := by
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hC_sq]
        push_cast
        rw [two_mul, add_smul]
      rw [h11, h12, h21, h22, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
      push_cast
      rfl
  · let M := Matrix.fromBlocks (C + 1) (C - 1) (C - 1) (-(C + 1))
    refine blockRepeat_of_dvd hdvd (pack_iso e2 M ?_ ?_)
    · rintro (i | i) (j | j)
      · by_cases hij : i = j
        · subst hij; simp [M, hC_diag i]
        · simp only [M, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.one_apply_ne hij, add_zero]
          exact hC_ent i j
      · by_cases hij : i = j
        · subst hij; simp [M, hC_diag i]
        · simp only [M, Matrix.fromBlocks_apply₁₂, Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]
          exact hC_ent i j
      · by_cases hij : i = j
        · subst hij; simp [M, hC_diag i]
        · simp only [M, Matrix.fromBlocks_apply₂₁, Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]
          exact hC_ent i j
      · by_cases hij : i = j
        · subst hij; simp [M, hC_diag i]
        · simp only [M, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.add_apply,
            Matrix.one_apply_ne hij, add_zero]
          rcases hC_ent i j with h | h | h <;> simp [h]
    · dsimp [M]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_sub,
        Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_one, hC_symm,
        Matrix.fromBlocks_multiply]
      have hsq_add : (C + 1) * (C + 1) = C * C + C + C + 1 := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        simp [add_assoc]
      have hsq_sub : (C - 1) * (C - 1) = C * C - C - C + 1 := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
        simp only [Matrix.mul_one, Matrix.one_mul]
        abel
      have hcross1 : (C + 1) * (C - 1) = C * C - 1 := by
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
        simp [sub_eq_add_neg, add_assoc]
      have hcross2 : (C - 1) * (C + 1) = C * C - 1 := by
        rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
        simp [sub_eq_add_neg, add_assoc]
      have h11 : (C + 1) * (C + 1) + (C - 1) * (C - 1) =
          ((2 * p + 2 : ℕ) : ℤ) • (1 : Matrix (Option (ZMod p)) _ ℤ) := by
        rw [hsq_add, hsq_sub, hC_sq]
        have hsum : (p : ℤ) • (1 : Matrix (Option (ZMod p)) _ ℤ) + C + C + 1 +
            ((p : ℤ) • 1 - C - C + 1) = (p : ℤ) • 1 + (p : ℤ) • 1 + 1 + 1 := by abel
        rw [hsum]
        push_cast
        rw [add_smul, two_mul, add_smul, two_smul]
        abel
      have h12 : (C + 1) * (C - 1) + (C - 1) * (-(C + 1)) = 0 := by
        rw [Matrix.mul_neg, hcross1, hcross2]
        abel
      have h21 : (C - 1) * (C + 1) + (-(C + 1)) * (C - 1) = 0 := by
        rw [Matrix.neg_mul, hcross1, hcross2]
        abel
      have h22 : (C - 1) * (C - 1) + (-(C + 1)) * (-(C + 1)) =
          ((2 * p + 2 : ℕ) : ℤ) • (1 : Matrix (Option (ZMod p)) _ ℤ) := by
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hsq_add, hsq_sub, hC_sq]
        have hsum : (p : ℤ) • (1 : Matrix (Option (ZMod p)) _ ℤ) - C - C + 1 +
            ((p : ℤ) • 1 + C + C + 1) = (p : ℤ) • 1 + (p : ℤ) • 1 + 1 + 1 := by abel
        rw [hsum]
        push_cast
        rw [add_smul, two_mul, add_smul, two_smul]
        abel
      rw [h11, h12, h21, h22, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
      push_cast
      rfl
