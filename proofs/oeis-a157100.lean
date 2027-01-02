import OMAStatements.S_oeis_a157100

-- Credit: @caa1982 (first Lean proof, #22214), @czm111111 (shorter proof).
-- Source: https://oeis.org/A157100, recurrence by R. J. Mathar.

open PowerSeries OMA.S_oeis_a157100 in
-- Substitute into the Catalan relation before differentiating.
theorem OMA.solution : type_of% @OMA.S_oeis_a157100.main := by
  intro n hn
  obtain ⟨m,rfl⟩ := le_iff_exists_add'.mp hn
  have q : X*(1-X)*A^2-A+(1+X) = 0 := by
    have u : HasSubst (X*(1-X^2) : ℚ⟦X⟧) := .of_constantCoeff_zero' (by simp)
    have e := congrArg (fun f => substAlgHom u (map (Nat.castRingHom ℚ) f))
      catalanSeries_sq_mul_X_add_one
    simp only [map_add,map_mul,map_pow,map_one,map_X,substAlgHom_X,coe_substAlgHom] at e
    unfold A
    linear_combination (1+X)*e
  have h := congr(d⁄dX ℚ $q)
  simp at h
  let D := d⁄dX ℚ A
  have g : A+X*(D-4 • A+X*(6 • A-5 • D+X*(4 • D-2 • A+X*(4 • D-2 • A-X*4 • D)))) =
      1-3 • X^2 := by grind
  apply_fun coeff (m+4) at g
  have z : constantCoeff (d⁄dX ℚ A) = coeff 1 A := by simpa using coeff_derivative A 0
  rcases m with _|m <;> simp [D,coeff_derivative,-nsmul_eq_mul,z] at g ⊢ <;> grind
