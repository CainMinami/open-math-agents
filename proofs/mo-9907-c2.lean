import OMAStatements.S_mo_9907_c2

open OMA.S_mo_9907_c2 Matrix Complex
open scoped ComplexConjugate

namespace SwapExample

noncomputable def U : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
noncomputable def H (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, a; a, -a]
noncomputable def d : Fin 2 → ℂ := ![1, -1]

lemma eig (a : ℂ) : H a * U = diagonal d * H a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, U, d, Matrix.mul_apply, Fin.sum_univ_two, diagonal]

lemma works (K : IntermediateField ℚ ℂ) (a : ℂ) (ha : a ∈ K)
    (hn : a * conj a + a * conj a = 1) : UnitaryDiagonalizable K U := by
  have h : H a * (H a)ᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_two, hn]
  refine ⟨H a, ?_, h, d, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [H, ha, K.neg_mem ha]
  · intro i
    fin_cases i <;> simp [d]
  · rw [eig, Matrix.mul_assoc, h, Matrix.mul_one]

noncomputable def G := IntermediateField.adjoin ℚ ({I} : Set ℂ)
noncomputable def R := IntermediateField.adjoin ℚ ({(↑(Real.sqrt 2) : ℂ)} : Set ℂ)

lemma gauss (z : ℂ) (hz : z ∈ G) : (∃ q : ℚ, z.re = q) ∧ (∃ q : ℚ, z.im = q) := by
  unfold G at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = I := hx
    exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
  | algebraMap x => exact ⟨⟨x, by simp⟩, ⟨0, by simp⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hy
    exact ⟨⟨a+c, by simp [ha,hc]⟩, ⟨b+d, by simp [hb,hd]⟩⟩
  | inv x _ hx =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
    refine ⟨⟨a/(a*a+b*b), ?_⟩, ⟨-b/(a*a+b*b), ?_⟩⟩ <;>
      simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, ha, hb]
  | mul x y _ _ hx hy =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hy
    refine ⟨⟨a*c-b*d, ?_⟩, ⟨a*d+b*c, ?_⟩⟩ <;> simp [ha,hb,hc,hd]

lemma realOnly (z : ℂ) (hz : z ∈ R) : z.im = 0 := by
  unfold R at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = (↑(Real.sqrt 2) : ℂ) := hx
    simp
  | algebraMap x => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx => simp [Complex.inv_im, hx]
  | mul x y _ _ hx hy => simp [hx, hy]

lemma goodG : UnitaryDiagonalizable G U := by
  apply works G ((1 + I) / 2)
  · exact G.div_mem (G.add_mem G.one_mem (IntermediateField.subset_adjoin ℚ _ (by simp)))
      (by rw [show (2 : ℂ) = 1 + 1 by norm_num]; exact G.add_mem G.one_mem G.one_mem)
  · rw [map_div₀, map_add, map_one, conj_I, map_ofNat]
    linear_combination -1 / 2 * Complex.I_sq

lemma goodR : UnitaryDiagonalizable R U := by
  apply works R ((↑(Real.sqrt 2) : ℂ) / 2)
  · exact R.div_mem (IntermediateField.subset_adjoin ℚ _ (by simp))
      (by rw [show (2 : ℂ) = 1 + 1 by norm_num]; exact R.add_mem R.one_mem R.one_mem)
  · have hs : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [map_div₀, Complex.conj_ofReal, map_ofNat]
    linear_combination hs / 2

lemma impossible (L : IntermediateField ℚ ℂ) (hg : L ≤ G) (hr : L ≤ R)
    (h : UnitaryDiagonalizable L U) : False := by
  obtain ⟨W, hw, hu, e, _, he⟩ := h
  have hev : W * U = diagonal e * W := by
    rw [← he, Matrix.mul_assoc, mul_eq_one_comm.mp hu, Matrix.mul_one]
  have h₀ := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hev
  have h₁ := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) hev
  simp [U, Matrix.mul_apply, Fin.sum_univ_two, diagonal] at h₀ h₁
  have hs : W 0 0 * W 0 0 = W 0 1 * W 0 1 := by
    calc
      _ = (e 0 * W 0 1) * W 0 0 := by rw [← h₁]
      _ = (e 0 * W 0 0) * W 0 1 := by ring
      _ = _ := by rw [← h₀]
  have hn := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hu
  have hc (j : Fin 2) : star (W 0 j) = W 0 j := by
    apply Complex.ext <;> simp [realOnly _ (hr (hw 0 j))]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hc,
    Matrix.one_apply_eq, ← hs] at hn
  obtain ⟨q, hq⟩ := (gauss _ (hg (hw 0 0))).1
  have ht := congrArg Complex.re hn
  simp [realOnly _ (hr (hw 0 0)), hq] at ht
  apply irrational_sqrt_two.ne_rat |2 * q|
  push_cast
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  nlinarith

end SwapExample

open SwapExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_9907_c2.main) := by
  intro claim
  have hc : ∀ z : ℂ, z ∈ (⊥ : IntermediateField ℚ ℂ) → star z ∈ (⊥ : IntermediateField ℚ ℂ) := by
    intro z hz
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
    exact IntermediateField.mem_bot.mpr ⟨q, by simp⟩
  have hU : HasEntriesIn ⊥ U := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [U]
  have hu : Uᴴ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hm : HasEntriesIn ⊥ (H 1) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hi : IsUnit (H 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    norm_num [H, Matrix.det_fin_two]
  have hd : ∀ i, d i ∈ (⊥ : IntermediateField ℚ ℂ) := by
    intro i
    fin_cases i <;> simp [d]
  obtain ⟨L, _, hl, least⟩ := claim ⊥ ⊥ inferInstance le_rfl hc 2 U hU hu
    ⟨H 1, hm, hi, d, hd, eig 1⟩
  exact impossible L (least G bot_le goodG) (least R bot_le goodR) hl
