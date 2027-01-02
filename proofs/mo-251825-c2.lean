import OMAStatements.S_mo_251825_c2

section

open OMA.S_mo_251825_c2 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_251825_c2.main := by
  intro m n _ A hA d hd a b hb hab
  have ha := hb.trans hab
  let D := diagonal d
  let W : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t => diagonal (fun i => (d i + t)⁻¹) * A
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ := fun t Y => A - W t * Y
  let Q : ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun t Y =>
    (R t Y)ᵀ * D * R t Y
  have hAi : Function.Injective A.mulVec :=
    Function.LeftInverse.injective (g := Aᵀ.mulVec) fun x => by simp [mulVec_mulVec, hA]
  have key : ∀ t, 0 < t → ∃ Y, T A d t = Aᵀ * D * A - Q t Y ∧
      ∀ Z, (Q t Z - Q t Y).PosSemidef := by
    intro t ht
    have hM : ((W t)ᵀ * D * W t).PosDef := by
      convert (PosDef.diagonal (d := fun i => (d i + t)⁻¹ * d i * (d i + t)⁻¹) fun i => by
        have := hd i; positivity).conjTranspose_mul_mul_same hAi using 1
      simp [W, D, ← diagonal_mul_diagonal, Matrix.mul_assoc]
    have hB : (W t)ᵀ * D * A = Aᵀ * D * W t := by
      simp only [W, D, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (diagonal _), (commute_diagonal _ _).eq, Matrix.mul_assoc]
    obtain ⟨Y, hY, hT⟩ : ∃ Y, (W t)ᵀ * D * W t * Y = Aᵀ * D * W t ∧ T A d t = Aᵀ * D * W t * Y :=
      ⟨_, mul_nonsing_inv_cancel_left _ _ hM.det_pos.ne'.isUnit,
        by simp only [T, W, D, transpose_mul, diagonal_transpose, Matrix.mul_assoc]⟩
    have h1 : (W t)ᵀ * D * R t Y = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc _ (W t), hY, hB, sub_self]
    have h2 (E : Matrix (Fin n) (Fin n) ℝ) : (W t * E)ᵀ * D * R t Y = 0 := by
      rw [transpose_mul, Matrix.mul_assoc Eᵀ, Matrix.mul_assoc Eᵀ, h1, Matrix.mul_zero]
    refine ⟨Y, ?_, fun Z => ?_⟩
    · have : Q t Y = Aᵀ * D * R t Y := by
        have e : (R t Y)ᵀ = Aᵀ - (W t * Y)ᵀ := transpose_sub _ _
        simp only [Q]
        rw [e, Matrix.sub_mul, Matrix.sub_mul, h2, sub_zero]
      rw [hT, this, Matrix.mul_sub, ← Matrix.mul_assoc _ (W t), sub_sub_cancel]
    · have e : R t Z = R t Y - W t * (Z - Y) := by simp only [R, Matrix.mul_sub]; abel
      have c : (R t Y)ᵀ * D * (W t * (Z - Y)) = 0 := by
        simpa [D, Matrix.mul_assoc] using congrArg transpose (h2 (Z - Y))
      have : Q t Z - Q t Y = (W t * (Z - Y))ᵀ * D * (W t * (Z - Y)) := by
        simp only [Q]
        rw [e, transpose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub _ (R t Y),
          Matrix.mul_sub _ (R t Y), c, h2]
        abel
      rw [this]
      exact (PosSemidef.diagonal fun i => (hd i).le).conjTranspose_mul_mul_same _
  obtain ⟨Y, hY, h⟩ := key a ha
  obtain ⟨Z, hZ, -⟩ := key b hb
  let r : Fin m → ℝ := fun i => (d i + b) / (d i + a)
  have hR : R a (Z + (a - b) • 1) = diagonal r * R b Z := by
    ext i j
    have := (add_pos (hd i) ha).ne'
    have := (add_pos (hd i) hb).ne'
    simp [R, W, r, Matrix.mul_assoc, Matrix.mul_add]
    field_simp
    ring
  have hD : D - diagonal r * D * diagonal r = diagonal fun i => d i * (1 - r i ^ 2) := by
    simp only [D, diagonal_mul_diagonal, diagonal_sub]
    congr 1; ext i; ring
  have p := (PosSemidef.diagonal (d := fun i => d i * (1 - r i ^ 2)) fun i => by
    have : r i ≤ 1 := (div_le_one (add_pos (hd i) ha)).mpr (by linarith)
    have : 0 ≤ r i := (div_pos (add_pos (hd i) hb) (add_pos (hd i) ha)).le
    exact mul_nonneg (hd i).le (by nlinarith)).conjTranspose_mul_mul_same (R b Z)
  convert (h (Z + (a - b) • 1)).add p using 1
  rw [hY, hZ]
  simp only [Q]
  rw [hR, ← hD]
  simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

end
