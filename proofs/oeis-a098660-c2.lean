import OMAStatements.S_oeis_a098660_c2
import Mathlib

namespace OMA.OEISA098660C2

open OMA.S_oeis_a098660_c2

open OMA.S_oeis_a098660_c2

open PowerSeries

theorem hsub : HasSubst (R - 1) := by
  apply HasSubst.of_constantCoeff_zero'
  simp [R]

theorem S_sq : S * S = 1 - 8 * X ^ 2 := by
  have h2 : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) * PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      (1 + X : ℚ⟦X⟧) := by
    rw [← binomialSeries_add]
    have e : (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) := by norm_num
    rw [e, binomialSeries_nat, pow_one]
  unfold S
  rw [← subst_mul hsub, h2, ← coe_substAlgHom hsub, map_add, map_one, coe_substAlgHom hsub,
    subst_X hsub]
  unfold R
  ring

theorem Dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  have h : (OfNat.ofNat n : ℚ⟦X⟧) = C (OfNat.ofNat n : ℚ) := (map_ofNat C n).symm
  rw [h]
  exact derivative_C

theorem dR : derivative ℚ (1 - 8 * X ^ 2 : ℚ⟦X⟧) = -(8 * (2 * X)) := by
  have D8 : derivative ℚ (8 : ℚ⟦X⟧) = 0 := Dnum 8
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, D8, derivative_X,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem cXD (f : ℚ⟦X⟧) (n : ℕ) : coeff n (X * derivative ℚ f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

theorem cXp (f : ℚ⟦X⟧) (j d : ℕ) : coeff (d + j) (X ^ j * f) = coeff d f := coeff_X_pow_mul f j d

theorem cX0 (j n : ℕ) (h : n ≠ j) : coeff n ((X : ℚ⟦X⟧) ^ j) = 0 := by
  rw [coeff_X_pow, if_neg h]

theorem two_ne : (2 : ℚ⟦X⟧) ≠ 0 := by
  have h2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
  rw [h2]
  intro h
  have h' := congrArg (constantCoeff (R := ℚ)) h
  rw [constantCoeff_C, map_zero] at h'
  norm_num at h'

theorem ode : ∃ H : ℚ⟦X⟧, (∀ n, a n = coeff (n + 1) H) ∧
    C 4 * (X * derivative ℚ H) + C 16 * (X * (X * derivative ℚ H))
      - C 32 * (X ^ 2 * (X * derivative ℚ H)) - C 128 * (X ^ 3 * (X * derivative ℚ H))
      = C 16 * (X * H) + C 32 * (X ^ 2 * H) + C 4 * X + C 8 * X ^ 2 := by
  refine ⟨(-1 + 8 * X ^ 2 + (1 + 4 * X) * S) * (4 - 32 * X ^ 2 : ℚ⟦X⟧)⁻¹, fun n => rfl, ?_⟩
  set H : ℚ⟦X⟧ := (-1 + 8 * X ^ 2 + (1 + 4 * X) * S) * (4 - 32 * X ^ 2 : ℚ⟦X⟧)⁻¹ with hHdef
  have hP : constantCoeff (4 - 32 * X ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    have h4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat C 4).symm
    rw [h4, map_sub, constantCoeff_C]
    simp
  have hH : (4 - 32 * X ^ 2 : ℚ⟦X⟧) * H = -1 + 8 * X ^ 2 + (1 + 4 * X) * S := by
    rw [hHdef, mul_comm (-1 + 8 * X ^ 2 + (1 + 4 * X) * S), ← mul_assoc,
      PowerSeries.mul_inv_cancel _ hP, one_mul]
  have hSS := S_sq
  have hS0 : S ≠ 0 := by
    intro h
    rw [h, mul_zero] at hSS
    have h' := congrArg (constantCoeff (R := ℚ)) hSS
    simp at h'
  have hY : S * (4 * H + 1) = 1 + 4 * X := by
    have h : S * (S * (4 * H + 1) - (1 + 4 * X)) = 0 := by
      linear_combination hH + (4 * H + 1) * hSS
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hS0
    · exact sub_eq_zero.mp h'
  have D4 : derivative ℚ (4 : ℚ⟦X⟧) = 0 := Dnum 4
  have h1 : S * derivative ℚ S = -8 * X := by
    have h := congrArg (derivative ℚ) hSS
    rw [Derivation.leibniz, dR] at h
    simp only [smul_eq_mul] at h
    have h2' : (2 : ℚ⟦X⟧) * (S * derivative ℚ S) = 2 * (-8 * X) := by linear_combination h
    exact mul_left_cancel₀ two_ne h2'
  have h2 : S * (4 * derivative ℚ H) + (4 * H + 1) * derivative ℚ S = 4 := by
    have h := congrArg (derivative ℚ) hY
    simp only [Derivation.leibniz, map_add, D4, derivative_X, Derivation.map_one_eq_zero,
      smul_eq_mul] at h
    linear_combination h
  simp only [map_ofNat]
  linear_combination X * ((1 + 4 * X) * S * h2
    + (4 * (4 * H + 1) - 4 * (1 + 4 * X) * derivative ℚ H) * hSS
    - (1 + 4 * X) * (4 * H + 1) * h1 - 4 * S * hY)

theorem main' : 
    ∀ n : ℕ, 3 ≤ n →
    ((n : ℚ) + 1) * a n + 4 * ((n : ℚ) - 1) * a (n - 1) + (-8 * (n : ℚ)) * a (n - 2)
      + (-32 * ((n : ℚ) - 2)) * a (n - 3) = 0
    := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨H, ha, hode⟩ := ode
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e2 : k + 3 - 2 = k + 1 := by omega
  have e3 : k + 3 - 3 = k := by omega
  have i1 : k + 3 + 1 = k + 4 := rfl
  have i2 : k + 2 + 1 = k + 3 := rfl
  have i3 : k + 1 + 1 = k + 2 := rfl
  rw [e1, e2, e3, ha, ha, ha, ha, i1, i2, i3]
  have hc := congrArg (coeff (k + 4)) hode
  have c0 : coeff (k + 4) (X * derivative ℚ H) = ((k + 4 : ℕ) : ℚ) * coeff (k + 4) H := cXD _ _
  have c1 : coeff (k + 4) (X * (X * derivative ℚ H)) = ((k + 3 : ℕ) : ℚ) * coeff (k + 3) H := by
    rw [coeff_succ_X_mul, cXD]
  have c2 : coeff (k + 4) (X ^ 2 * (X * derivative ℚ H)) =
      ((k + 2 : ℕ) : ℚ) * coeff (k + 2) H := by
    rw [cXp _ 2 (k + 2), cXD]
  have c3 : coeff (k + 4) (X ^ 3 * (X * derivative ℚ H)) =
      ((k + 1 : ℕ) : ℚ) * coeff (k + 1) H := by
    rw [cXp _ 3 (k + 1), cXD]
  have d1 : coeff (k + 4) (X * H) = coeff (k + 3) H := coeff_succ_X_mul _ _
  have d2 : coeff (k + 4) (X ^ 2 * H) = coeff (k + 2) H := cXp _ 2 (k + 2)
  have r1 : coeff (k + 4) (X : ℚ⟦X⟧) = 0 := by
    rw [coeff_X, if_neg (by omega)]
  have r2 := cX0 2 (k + 4) (by omega)
  simp only [map_add, map_sub, coeff_C_mul, c0, c1, c2, c3, d1, d2, r1, r2] at hc
  push_cast at hc ⊢
  linear_combination (1 / 4 : ℚ) * hc

end OMA.OEISA098660C2

theorem OMA.solution : type_of% @OMA.S_oeis_a098660_c2.main := by
  exact OMA.OEISA098660C2.main'
