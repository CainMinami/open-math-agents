import OMAStatements.S_mo_41808_c2

open Matrix

namespace OMA.S_mo_41808_c2

variable {n : ℕ} {M U X : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}

private lemma col_dot (hU : Uᵀ * U = 1) (i j : Fin n) :
    U.col i ⬝ᵥ U.col j = if i = j then 1 else 0 := by
  change (Uᵀ * U) i j = _
  rw [hU, Matrix.one_apply]

private lemma variance_of_eigenvector (hU : Uᵀ * U = 1)
    (he : M * U = U * diagonal d) (j : Fin n) :
    projectedVariance M (U.col j) = d j := by
  change (Uᵀ * (M * U)) j j = _
  rw [he, ← Matrix.mul_assoc, hU, Matrix.one_mul, diagonal_apply_eq]

/- 在 U 的坐标中，投影方差是各坐标平方以特征值为权的和。 -/
private lemma spectral_basis_is_principal (hU : Uᵀ * U = 1)
    (hd : Antitone d) (he : M * U = U * diagonal d) :
    IsPrincipalComponentBasis M U := by
  refine ⟨hU, ?_⟩
  intro j v hv
  let w := Uᵀ *ᵥ v
  have hrec : U *ᵥ w = v := by
    unfold w
    rw [mulVec_mulVec, mul_eq_one_comm.mp hU, one_mulVec]
  have hmv : M *ᵥ v = U *ᵥ (diagonal d *ᵥ w) := by
    rw [mulVec_mulVec, ← he, ← mulVec_mulVec, hrec]
  have hcoord (y : Fin n → ℝ) : v ⬝ᵥ (U *ᵥ y) = w ⬝ᵥ y := by
    rw [dotProduct_mulVec]
    unfold w
    rw [mulVec_transpose]
  have hvv : v ⬝ᵥ v = w ⬝ᵥ w := by
    simpa only [hrec] using hcoord w
  rw [variance_of_eigenvector hU he j, projectedVariance, hmv, hcoord, hvv]
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hkj : k < j
  · have hw : w k = 0 := hv k hkj
    simp [hw]
  · rw [← mul_assoc, mul_comm (w k) (d k), mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd (le_of_not_gt hkj)) (mul_self_nonneg _)

private lemma loading_formula (hU : Uᵀ * U = 1) (he : M * U = U * diagonal d)
    (i j : Fin n) :
    (M * U) i j / Real.sqrt (projectedVariance M (U.col j)) =
      (U * diagonal (Real.sqrt ∘ d)) i j := by
  rw [variance_of_eigenvector hU he, he, mul_diagonal, mul_diagonal,
    Function.comp_apply, mul_div_assoc, Real.div_sqrt]

private lemma spectral_to_loading (hx : IsOrderedSpectralFactor M X) :
    IsPCALoadingMatrix M X := by
  obtain ⟨U, d, hU, hd, _, he, rfl⟩ := hx
  exact ⟨U, spectral_basis_is_principal hU hd he, fun i j => (loading_formula hU he i j).symm⟩

private lemma gram_factor (hx : IsOrderedSpectralFactor M X) : X * Xᵀ = M := by
  obtain ⟨U, d, hU, _, hn, he, rfl⟩ := hx
  have hs : diagonal (Real.sqrt ∘ d) * diagonal (Real.sqrt ∘ d) = diagonal d := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hn i))
  rw [transpose_mul, diagonal_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc U,
    hs, ← he, Matrix.mul_assoc, mul_eq_one_comm.mp hU, Matrix.mul_one]

private lemma covariance_symm (hM : M.PosSemidef) (v w : Fin n → ℝ) :
    v ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ v) := by
  have hs : Mᵀ = M := isHermitian_iff_isSymm.mp hM.isHermitian
  simpa only [hs] using dotProduct_transpose_mulVec M v w

/- 对 i < j，考察 t uᵢ + uⱼ 的方差。二次项抵消后得到关于 t 的线性上界，
   它对一切实数 t 成立，故交叉项为零。 -/
private lemma covariance_zero (hM : M.PosSemidef) (hp : IsPrincipalComponentBasis M U)
    {i j : Fin n} (hij : i < j) : U.col i ⬝ᵥ (M *ᵥ U.col j) = 0 := by
  have bound (t : ℝ) :
      2 * t * (U.col i ⬝ᵥ (M *ᵥ U.col j)) ≤
        projectedVariance M (U.col i) - projectedVariance M (U.col j) := by
    have hv : ∀ k < i, U.col k ⬝ᵥ (t • U.col i + U.col j) = 0 := by
      intro k hk
      simp only [dotProduct_add, dotProduct_smul, col_dot hp.1,
        if_neg hk.ne, if_neg (hk.trans hij).ne, smul_zero, add_zero]
    have h := hp.2 i _ hv
    simp only [projectedVariance, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, col_dot hp.1, if_true,
      if_neg hij.ne, if_neg hij.ne', covariance_symm hM (U.col j) (U.col i)] at h
    unfold projectedVariance
    linarith only [h]
  by_contra hc
  let b := projectedVariance M (U.col i) - projectedVariance M (U.col j)
  have h := bound ((b + 1) / (2 * (U.col i ⬝ᵥ (M *ᵥ U.col j))))
  rw [mul_comm 2, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hc)] at h
  unfold b at h
  linarith only [h]

private lemma principal_to_spectral (hM : M.PosSemidef) (hp : IsPrincipalComponentBasis M U) :
    let d := fun j => projectedVariance M (U.col j)
    Antitone d ∧ (∀ j, 0 ≤ d j) ∧ M * U = U * diagonal d := by
  let d := fun j => projectedVariance M (U.col j)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hv : ∀ k < i, U.col k ⬝ᵥ U.col j = 0 := by
      intro k hk
      rw [col_dot hp.1, if_neg (hk.trans_le hij).ne]
    simpa only [col_dot hp.1, if_true, mul_one] using hp.2 i (U.col j) hv
  · intro j
    simpa only [projectedVariance, star_trivial] using hM.dotProduct_mulVec_nonneg (U.col j)
  · have hd : Uᵀ * (M * U) = diagonal d := by
      ext i j
      change (U.col i ⬝ᵥ (M *ᵥ U.col j)) = _
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [diagonal_apply_ne _ hij.ne, covariance_zero hM hp hij]
      · rw [diagonal_apply_eq]; rfl
      · rw [diagonal_apply_ne _ hji.ne', covariance_symm hM, covariance_zero hM hp hji]
    rw [← hd, ← Matrix.mul_assoc, mul_eq_one_comm.mp hp.1, Matrix.one_mul]

private lemma loading_to_spectral (hM : M.PosSemidef) (hx : IsPCALoadingMatrix M X) :
    IsOrderedSpectralFactor M X := by
  obtain ⟨U, hp, hX⟩ := hx
  obtain ⟨hd, hn, he⟩ := principal_to_spectral hM hp
  refine ⟨U, _, hp.1, hd, hn, he, ?_⟩
  ext i j
  exact (hX i j).trans (loading_formula hp.1 he i j)

/- 同步重排特征值和特征向量，避免假设 Mathlib 的任意有限索引已经有序。 -/
private lemma exists_factor (hM : M.PosSemidef) : ∃ X, IsOrderedSpectralFactor M X := by
  let h := hM.isHermitian
  let E : Matrix (Fin n) (Fin n) ℝ := h.eigenvectorUnitary
  let p := Tuple.sort (fun i => -h.eigenvalues i)
  let U := E.submatrix id p
  let d := h.eigenvalues ∘ p
  have hE : Eᵀ * E = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact h.eigenvectorUnitary.property.1
  refine ⟨U * diagonal (Real.sqrt ∘ d), U, d, ?_, ?_, ?_, ?_, rfl⟩
  · ext i j
    change E.col (p i) ⬝ᵥ E.col (p j) = _
    simp only [col_dot hE, p.injective.eq_iff, Matrix.one_apply]
  · intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun k => -h.eigenvalues k) hij)
  · exact fun j => hM.eigenvalues_nonneg (p j)
  · ext i j
    rw [mul_diagonal]
    change (M *ᵥ ⇑(h.eigenvectorBasis (p j))) i = U i j * h.eigenvalues (p j)
    rw [h.mulVec_eigenvectorBasis, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl

/- 单位阵的任一正交基都是特征基。旋转九十度的矩阵平方为负单位阵。 -/
private lemma not_always_square_root :
    ∃ M X : Matrix (Fin 2) (Fin 2) ℝ, M.PosDef ∧
      IsOrderedSpectralFactor M X ∧ X * X ≠ M := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  refine ⟨1, R, PosDef.one, ⟨R, fun _ => 1, ?_, antitone_const, fun _ => zero_le_one,
    ?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · rw [diagonal_one, Matrix.one_mul, Matrix.mul_one]
  · simp [Function.comp_def]
  · intro he
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) he
    norm_num [R, Matrix.mul_apply, Fin.sum_univ_two] at h

end OMA.S_mo_41808_c2

open OMA.S_mo_41808_c2

theorem OMA.solution : type_of% @OMA.S_mo_41808_c2.main := by
  refine ⟨?_, not_always_square_root⟩
  intro n M hM
  exact ⟨exists_factor hM, fun _ => ⟨spectral_to_loading, loading_to_spectral hM⟩,
    fun _ hx => gram_factor (loading_to_spectral hM hx)⟩
