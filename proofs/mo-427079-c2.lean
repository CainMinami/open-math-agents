import OMAStatements.S_mo_427079_c2

open OMA.S_mo_427079_c2 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_427079_c2.main := by
  intro N i w a b c d h₁ h₂
  have hu : IsUnit (x i 0 * x i 1 * x i 2 * x i 3) := by
    simpa only [overlap, map_mul, x] using
      (IsLocalization.Away.algebraMap_isUnit (S := Sections i) (overlap i))
  rw [IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.mul_iff] at hu
  obtain ⟨D, hD⟩ := (hu.2.pow d).mul (hu.1.1.1.pow a)
  let B := x i 2 ^ c * x i 1 ^ b
  refine ⟨B * ↑D⁻¹, ((hu.1.2.pow c).mul (hu.1.1.2.pow b)).mul D⁻¹.isUnit, ?_, ?_⟩
  · rw [← hD, mul_assoc, Units.inv_mul, mul_one]
  rintro ⟨φ, hφ⟩
  have he := hφ 1
  rw [map_one, mul_one] at he
  have eq : x i 3 ^ d * x i 0 ^ a = B := by
    rw [← hD, ← one_mul (D : Sections i), he, mul_assoc, Units.inv_mul, mul_one]
  have hn : overlap i ≠ 0 := by
    unfold overlap
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
      (X_ne_zero _)) (X_ne_zero _)
  unfold B x at eq
  rw [← map_pow, ← map_pow, ← map_mul, ← map_pow, ← map_pow, ← map_mul] at eq
  have e := IsLocalization.injective (Sections i) (powers_le_nonZeroDivisors_of_noZeroDivisors hn) eq
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      simp [ha, hb] at h₁
    have t := congrArg (eval (fun j => if j = i 1 then (0 : ℂ) else 1)) e
    simp [i.injective.eq_iff, hb, ha] at t
  · have t := congrArg (eval (fun j => if j = i 0 then (0 : ℂ) else 1)) e
    simp [i.injective.eq_iff, ha] at t
