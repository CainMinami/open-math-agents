import OMAStatements.S_mo_123085_c2
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_123085_c2.main := by
  intro n d hd
  constructor
  · intro S R hS hdiag hR l x
    have hsym : Rᵀ = R := by
      have hs : Sᵀ = S := by
        rw [← conjTranspose_eq_transpose_of_trivial, hS.isHermitian.eq]
      ext i j
      rw [transpose_apply, hR, hR, show S j i = S i j from congrFun (congrFun hs i) j,
        mul_comm (d j)]
    have H : R.IsHermitian := by
      show Rᴴ = R
      rwa [conjTranspose_eq_transpose_of_trivial]
    let U : Matrix (Fin n) (Fin n) ℝ := H.eigenvectorUnitary
    have hu : U * Uᵀ = 1 := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact H.eigenvectorUnitary.property.2
    let y := fun i => d i * x i
    let z := fun i => x i / d i
    have transform : S *ᵥ x = l • x ↔ R *ᵥ y = l • z := by
      have aux (i : Fin n) : (R *ᵥ y) i = (S *ᵥ x) i / d i := by
        simp only [mulVec, dotProduct, y, hR, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        have hi := (hd i).ne'
        have hj := (hd j).ne'
        field_simp
      simp only [funext_iff, aux, Pi.smul_apply, smul_eq_mul, z, ← mul_div_assoc,
        div_left_inj' (hd _).ne']
    have proj (m : ℝ) (v : Fin n → ℝ) (hv : R *ᵥ v = m • v) :
        v ⬝ᵥ (R *ᵥ y) = m * (v ⬝ᵥ y) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsym, hv, smul_dotProduct, smul_eq_mul]
    constructor
    · rw [transform]
      constructor
      · intro e m v hv
        change m * (v ⬝ᵥ y) = l * (v ⬝ᵥ z)
        rw [← proj m v hv, e, dotProduct_smul, smul_eq_mul]
      · intro h
        have eq : Uᵀ *ᵥ (R *ᵥ y) = Uᵀ *ᵥ (l • z) := by
          funext i
          change (Uᵀ i) ⬝ᵥ (R *ᵥ y) = (Uᵀ i) ⬝ᵥ (l • z)
          rw [proj (H.eigenvalues i) (Uᵀ i) (H.mulVec_eigenvectorBasis i), dotProduct_smul, smul_eq_mul]
          exact h _ _ (H.mulVec_eigenvectorBasis i)
        have back (w : Fin n → ℝ) : U *ᵥ (Uᵀ *ᵥ w) = w := by
          rw [mulVec_mulVec, hu, one_mulVec]
        simpa only [back] using congrArg (U *ᵥ ·) eq
    · intro hx he a b p q ha hb hp hm
      have parseval (u w : Fin n → ℝ) : (Uᵀ *ᵥ u) ⬝ᵥ (Uᵀ *ᵥ w) = u ⬝ᵥ w := by
        rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hu, one_mulVec]
      have hz : y ⬝ᵥ z = x ⬝ᵥ x := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [y, z]
        have hi := (hd i).ne'
        field_simp
      have energy : y ⬝ᵥ (R *ᵥ y) = l * (x ⬝ᵥ x) := by
        rw [transform.mp he, dotProduct_smul, hz, smul_eq_mul]
      have spectral : a * (y ⬝ᵥ y) ≤ y ⬝ᵥ (R *ᵥ y) ∧ y ⬝ᵥ (R *ᵥ y) ≤ b * (y ⬝ᵥ y) := by
        rw [← parseval y y, ← parseval y (R *ᵥ y)]
        simp only [dotProduct, Finset.mul_sum]
        constructor <;> apply Finset.sum_le_sum <;> intro i _
        all_goals
          let v := Uᵀ i
          have ev : R *ᵥ v = H.eigenvalues i • v := H.mulVec_eigenvectorBasis i
          simp only [mulVec]
          by_cases hv : v = 0
          · rw [show Uᵀ i = 0 from hv]
            simp
          have bounds := hm _ v hv ev
          rw [proj _ v ev]
          nlinarith [mul_nonneg (sub_nonneg.mpr bounds.1) (sq_nonneg (v ⬝ᵥ y)),
            mul_nonneg (sub_nonneg.mpr bounds.2) (sq_nonneg (v ⬝ᵥ y))]
      have scale : p * (x ⬝ᵥ x) ≤ y ⬝ᵥ y ∧ y ⬝ᵥ y ≤ q * (x ⬝ᵥ x) := by
        simp only [dotProduct, Finset.mul_sum, y]
        constructor <;> apply Finset.sum_le_sum <;> intro i _
        · nlinarith [mul_le_mul_of_nonneg_right (hdiag i ▸ (hp i).1 : p ≤ d i ^ 2) (sq_nonneg (x i))]
        · nlinarith [mul_le_mul_of_nonneg_right (hdiag i ▸ (hp i).2 : d i ^ 2 ≤ q) (sq_nonneg (x i))]
      have pos : 0 < x ⬝ᵥ x := by
        simpa using (Matrix.PosDef.one (n := Fin n) (R := ℝ)).dotProduct_mulVec_pos hx
      rw [energy] at spectral
      constructor <;> apply le_of_mul_le_mul_right _ pos <;> rw [mul_assoc]
      · exact (mul_le_mul_of_nonneg_left scale.1 ha).trans spectral.1
      · exact spectral.2.trans (mul_le_mul_of_nonneg_left scale.2 hb)
  · rintro ⟨i,j,hij⟩ J
    have rankone (x : Fin n → ℝ) : vecMulVec d d *ᵥ x = (d ⬝ᵥ x) • d := by
      rw [vecMulVec_mulVec]
      ext k
      exact mul_comm _ _
    refine ⟨vecMulVec d d, ?_, ?_, ?_, rankone d, ?_, ?_⟩
    · simpa using posSemidef_vecMulVec_self_star d
    · intro k
      exact (sq (d k)).symm
    · intro k t
      exact (div_self (mul_pos (hd k) (hd t)).ne').symm
    · intro l x hl e
      rw [rankone] at e
      exact ⟨l⁻¹ * (d ⬝ᵥ x), by rw [mul_smul, e, inv_smul_smul₀ hl]⟩
    · intro m e
      have eq (k : Fin n) : ∑ t, d t = m * d k := by
        simpa [J, mulVec, dotProduct] using congrFun e k
      have hpos : 0 < ∑ t, d t := Finset.sum_pos (fun t _ => hd t) ⟨i, Finset.mem_univ _⟩
      have hn : m ≠ 0 := by
        intro h
        rw [eq i, h, zero_mul] at hpos
        exact lt_irrefl _ hpos
      exact hij (mul_left_cancel₀ hn ((eq i).symm.trans (eq j)))
