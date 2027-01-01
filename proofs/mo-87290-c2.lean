import OMAStatements.S_mo_87290_c2

private theorem combine {R : Type} [Ring R] (a b₁ b₂ f₁ g₁ f₂ g₂ u : R)
    (hu : a * b₂ = u * b₂ * a)
    (h₁ : f₁ * a + g₁ * b₁ = 1) (h₂ : f₂ * a + g₂ * b₂ = 1) :
    (f₂ + g₂ * f₁ * u * b₂) * a + g₂ * g₁ * (b₁ * b₂) = 1 := by
  calc
    _ = f₂ * a + g₂ * (f₁ * (u * b₂ * a) + g₁ * (b₁ * b₂)) := by
      simp only [add_mul, mul_add, mul_assoc, add_assoc]
    _ = f₂ * a + g₂ * ((f₁ * a + g₁ * b₁) * b₂) := by
      rw [← hu, add_mul, mul_assoc f₁, mul_assoc g₁]
    _ = 1 := by rw [h₁, one_mul, h₂]

theorem OMA.solution : type_of% @OMA.S_mo_87290_c2.main := by
  constructor
  · let x : Fin 7 → MvPolynomial (Fin 7) ℤ := MvPolynomial.X
    refine ⟨x 5 + x 6 * x 3 * x 2, x 6 * x 4, ?_⟩
    intro R _ a b₁ b₂ f₁ g₁ f₂ g₂ h₁ h₂
    simpa [x] using combine a b₁ b₂ f₁ g₁ f₂ g₂ 1 (by rw [one_mul, mul_comm]) h₁ h₂
  · let x : Fin 8 → FreeAlgebra ℤ (Fin 8) := FreeAlgebra.ι ℤ
    refine ⟨x 5 + x 6 * x 3 * x 7 * x 2, x 6 * x 4, ?_⟩
    intro R _ a b₁ b₂ f₁ g₁ f₂ g₂ u hu h₁ h₂
    simpa [x] using combine a b₁ b₂ f₁ g₁ f₂ g₂ ↑u hu h₁ h₂
