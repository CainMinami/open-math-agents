import OMAStatements.S_mo_223661_c2

open OMA.S_mo_223661_c2

private theorem diagonalMode (j : ℕ) (x : ℝ) :
    zernike2 j j x / Real.sqrt (2 * j + 2) = x ^ j := by
  have h : Real.sqrt (2 * (j : ℝ) + 2) ≠ 0 := by positivity
  rw [div_eq_iff h]
  simp [zernike2, hyper, hyperCoeff, poch, mul_comm]

private theorem planeSum_eq (d : ℕ) (γ ρ : ℝ) :
    planeSum d γ (ρ * Real.cos γ) (ρ * Real.sin γ) = ρ ^ d := by
  have h : Real.cos γ * (ρ * Real.cos γ) + Real.sin γ * (ρ * Real.sin γ) = ρ := by
    linear_combination ρ * Real.sin_sq_add_cos_sq γ
  calc
    _ = (Real.cos γ * (ρ * Real.cos γ) + Real.sin γ * (ρ * Real.sin γ)) ^ d := by
      rw [planeSum, add_pow]
      apply Finset.sum_congr rfl
      intro j _
      rw [diagonalMode, diagonalMode, mul_pow, mul_pow]
      ring
    _ = _ := by rw [h]

theorem OMA.solution : type_of% @OMA.S_mo_223661_c2.main := by
  intro n l _ ρ γ ρ₁ ρ₂ _ _ _ h₁ h₂ _ _
  subst ρ₁
  subst ρ₂
  unfold zernike4
  split
  · dsimp only [hyper]
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [planeSum_eq, pow_add, pow_mul]
    ring
  · rfl
