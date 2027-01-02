import OMAStatements.S_oeis_a080244_c2
import Mathlib

-- Upstream: lefttosolve statements/oeis-a080244-c2.lean (declaration OMA.S_oeis_a080244_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof. With R = 1 + 6X + X^2, S^2 = R (binomial series (1+X)^(1/2) squared is 1 + X), so
-- 2 S S' = R' and 2 R S' = R' S. The generating function F satisfies 2 D F = -1 - X + 2X^2 + S
-- with D = 1 + X + X^2 - X^3; eliminating S gives the first-order equation
-- R D F' + (R D' - (3 + X) D) F = 1 + X + 9X^2 + X^3. Writing F = X G (G = sum a(n) x^n) this is
-- A (X G') + B G = 1 + X + 9X^2 + X^3 with A = R D = 1 + 7X + 8X^2 + 6X^3 - 5X^4 - X^5 and
-- B = 1 + 5X + 12X^2 + 12X^3 - 19X^4 - 3X^5; its coefficient of x^n, n >= 5, is the recurrence.

namespace W78a080244

open PowerSeries OMA.S_oeis_a080244_c2

lemma hq : HasSubst (R - 1 : ℚ⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp [R])

lemma S_eq : S = (substAlgHom hq : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) := by
  rw [coe_substAlgHom]; rfl

lemma S_sq : S * S = 1 + 6 * X + X ^ 2 := by
  have h1 : PowerSeries.binomialSeries ℚ (1 : ℚ) = 1 + X := by
    simpa using PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) 1
  have h2 : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) * PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) = 1 + X := by
    rw [← PowerSeries.binomialSeries_add]; norm_num [h1]
  rw [S_eq, ← map_mul, h2, map_add, map_one, substAlgHom_X]
  simp [R]

lemma S_const : constantCoeff S = 1 := by
  have hB := eq_X_mul_shift_add_const (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))
  rw [PowerSeries.binomialSeries_constantCoeff, map_one] at hB
  rw [S_eq, hB, map_add, map_mul, substAlgHom_X, map_one, map_add, map_mul]
  simp [R]

lemma d_two : (derivative ℚ) (2 : ℚ⟦X⟧) = 0 := by simpa using (derivative ℚ).map_natCast 2
lemma d_six : (derivative ℚ) (6 : ℚ⟦X⟧) = 0 := by simpa using (derivative ℚ).map_natCast 6

lemma dS : 2 * S * (derivative ℚ) S = 6 + 2 * X := by
  have h := congrArg (derivative ℚ) S_sq
  simp only [Derivation.leibniz, smul_eq_mul, map_add, sq, Derivation.map_one_eq_zero,
    derivative_X, d_six] at h
  linear_combination h

lemma cc2 : constantCoeff (2 : ℚ⟦X⟧) = 2 := by rw [← map_ofNat C 2, constantCoeff_C]
lemma cc4 : constantCoeff (4 : ℚ⟦X⟧) = 4 := by rw [← map_ofNat C 4, constantCoeff_C]

noncomputable def Den : ℚ⟦X⟧ := 2 + 2 * X + 2 * X ^ 2 - 2 * X ^ 3

noncomputable def F : ℚ⟦X⟧ := (-1 - X + 2 * X ^ 2 + S) * Den⁻¹

lemma hF : Den * F = -1 - X + 2 * X ^ 2 + S := by
  have h : Den * Den⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [Den, cc2])
  rw [F, mul_comm (-1 - X + 2 * X ^ 2 + S), ← mul_assoc, h, one_mul]

lemma dDen : (derivative ℚ) Den = 2 + 4 * X - 6 * X ^ 2 := by
  simp only [Den, sq, pow_succ, pow_zero, one_mul, map_add, map_sub, Derivation.leibniz,
    smul_eq_mul, derivative_X, d_two]
  ring

lemma F_const : constantCoeff F = 0 := by
  rw [F, map_mul]
  simp [S_const]

lemma star : (1 + 6 * X + X ^ 2) * (1 + X + X ^ 2 - X ^ 3) * (derivative ℚ) F
    + ((1 + 6 * X + X ^ 2) * (1 + 2 * X - 3 * X ^ 2) - (3 + X) * (1 + X + X ^ 2 - X ^ 3)) * F
    = 1 + X + 9 * X ^ 2 + X ^ 3 := by
  have e1 := S_sq
  have e2 := dS
  have e3 := hF
  have e4 := congrArg (derivative ℚ) hF
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, map_neg, sq,
    Derivation.map_one_eq_zero, derivative_X, d_two, dDen] at e4
  rw [Den] at e3
  have h4 : (4 : ℚ⟦X⟧) * ((1 + 6 * X + X ^ 2) * (1 + X + X ^ 2 - X ^ 3) * (derivative ℚ) F
    + ((1 + 6 * X + X ^ 2) * (1 + 2 * X - 3 * X ^ 2) - (3 + X) * (1 + X + X ^ 2 - X ^ 3)) * F
    - (1 + X + 9 * X ^ 2 + X ^ 3)) = 0 := by
    rw [Den] at e4
    linear_combination 2 * (1 + 6 * X + X ^ 2) * e4 - 2 * (derivative ℚ) S * e1 + S * e2
      - 2 * (3 + X) * e3
  have h40 : (4 : ℚ⟦X⟧) ≠ 0 := by
    intro h; have := congrArg constantCoeff h; rw [cc4, map_zero] at this; norm_num at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h40)

noncomputable def G : ℚ⟦X⟧ := mk fun p => coeff (p + 1) F

lemma hFG : F = X * G := by
  have h := eq_X_mul_shift_add_const F
  rw [F_const, map_zero, add_zero] at h
  exact h

lemma hG (j : ℕ) : coeff j G = a j := by
  simp [G, F, Den, a]

lemma hH (j : ℕ) : coeff j (X * (derivative ℚ) G) = coeff j G * j := by
  rcases j with _ | j
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

lemma key : C (1 : ℚ) * (X * (derivative ℚ) G) + C (7 : ℚ) * (X ^ 1 * (X * (derivative ℚ) G))
    + C (8 : ℚ) * (X ^ 2 * (X * (derivative ℚ) G)) + C (6 : ℚ) * (X ^ 3 * (X * (derivative ℚ) G))
    + C (-5 : ℚ) * (X ^ 4 * (X * (derivative ℚ) G)) + C (-1 : ℚ) * (X ^ 5 * (X * (derivative ℚ) G))
    + C (1 : ℚ) * G + C (5 : ℚ) * (X ^ 1 * G) + C (12 : ℚ) * (X ^ 2 * G)
    + C (12 : ℚ) * (X ^ 3 * G) + C (-19 : ℚ) * (X ^ 4 * G) + C (-3 : ℚ) * (X ^ 5 * G)
    = C (1 : ℚ) + C (1 : ℚ) * X ^ 1 + C (9 : ℚ) * X ^ 2 + C (1 : ℚ) * X ^ 3 := by
  have h := star
  have hd : (derivative ℚ) F = X * (derivative ℚ) G + G := by
    rw [hFG, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X, mul_one]
  rw [hd, hFG] at h
  simp only [map_neg, map_one, map_ofNat, pow_one, one_mul]
  linear_combination h

end W78a080244

open W78a080244 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a080244_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have h := congrArg (coeff (m + 5)) key
  simp only [map_add, coeff_C_mul, coeff_X_pow_mul', coeff_C, coeff_X_pow,
    if_pos (show 1 ≤ m + 5 by omega), if_pos (show 2 ≤ m + 5 by omega),
    if_pos (show 3 ≤ m + 5 by omega), if_pos (show 4 ≤ m + 5 by omega),
    if_pos (show 5 ≤ m + 5 by omega), if_neg (show m + 5 ≠ 0 by omega),
    if_neg (show m + 5 ≠ 1 by omega), if_neg (show m + 5 ≠ 2 by omega),
    if_neg (show m + 5 ≠ 3 by omega), show m + 5 - 1 = m + 4 by omega,
    show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega,
    show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, hH, hG,
    mul_zero, add_zero] at h
  simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega,
    show m + 5 - 5 = m by omega]
  push_cast at h ⊢
  linear_combination h
