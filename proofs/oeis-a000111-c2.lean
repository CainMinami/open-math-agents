import OMAStatements.S_oeis_a000111_c2

open PowerSeries OMA.S_oeis_a000111_c2

namespace Gladkovskii

noncomputable section

private lemma sin_zero : constantCoeff sinSeries = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, sinSeries, coeff_mk]
  simp [trigCycle]

private lemma cos_zero : constantCoeff cosSeries = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, cosSeries, coeff_mk]
  simp [trigCycle]

private lemma dsin : PowerSeries.derivative ℚ sinSeries = cosSeries := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, sinSeries, cosSeries, coeff_mk, coeff_mk, trigCycle, Nat.factorial_succ]
  push_cast
  field_simp

private lemma dcos : PowerSeries.derivative ℚ cosSeries = -sinSeries := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, cosSeries, sinSeries, map_neg, coeff_mk, coeff_mk,
    trigCycle, Nat.factorial_succ]
  push_cast
  field_simp

private lemma trig_sq : sinSeries ^ 2 + cosSeries ^ 2 = 1 := by
  apply PowerSeries.derivative.ext
  · rw [map_add, derivative_pow, derivative_pow, dsin, dcos, derivative_one]
    norm_num
    ring
  · simp [sin_zero, cos_zero]

/-- 微分方程 2y' = y² + 1 的残差，乘以 2 以避免除法。 -/
private def err (y : PowerSeries ℚ) : PowerSeries ℚ := 2 * (2 * PowerSeries.derivative ℚ y - y ^ 2 - 1)

private lemma trig_err : err (sinSeries * cosSeries⁻¹ + cosSeries⁻¹) = 0 := by
  have h := PowerSeries.mul_inv_cancel cosSeries (by rw [cos_zero]; exact one_ne_zero)
  simp only [err, map_add, Derivation.leibniz, smul_eq_mul, derivative_inv', dsin, dcos]
  linear_combination 2 * (cosSeries⁻¹)^2 * trig_sq - 2 * (cosSeries * cosSeries⁻¹ - 1) * h

/-- 残差到 N 次以下为零，且初值相同，则解到 N 次为止的系数相同。 -/
private lemma agree (f g : PowerSeries ℚ) (N : ℕ) (h0 : constantCoeff f = constantCoeff g)
    (hf : err f = 0) (hg : X ^ N ∣ err g) :
    ∀ m ≤ N, coeff m f = coeff m g := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    cases m with
    | zero => rwa [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
    | succ m =>
      have hfg : (X : PowerSeries ℚ) ^ (m + 1) ∣ f - g := by
        apply X_pow_dvd_iff.mpr
        intro i hi
        rw [map_sub, ih i hi (by omega), sub_self]
      have hder : (X : PowerSeries ℚ) ^ (m + 1) ∣ 2 * (2 * PowerSeries.derivative ℚ (f - g)) := by
        have h1 : (X : PowerSeries ℚ) ^ (m + 1) ∣ err f - err g := by
          rw [hf, zero_sub]
          exact dvd_neg.mpr (dvd_trans (pow_dvd_pow X hm) hg)
        rw [show 2 * (2 * PowerSeries.derivative ℚ (f - g)) = err f - err g + 2 * ((f - g) * (f + g)) by
          unfold err
          rw [map_sub]
          ring]
        exact dvd_add h1 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hfg _) _)
      have h := X_pow_dvd_iff.mp hder m (Nat.lt_succ_self m)
      simp only [two_mul, map_add, coeff_derivative, map_sub] at h
      have hz : (coeff (m+1) f - coeff (m+1) g) * ((m : ℚ) + 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))

private lemma U_zero (n k : ℕ) :
    constantCoeff (Utrunc n k) = 4 * (k : ℚ) + 1 := by
  cases n <;> simp [Utrunc]

/-- 将一对相邻的分母合并。分别取 x = X 和 x = -X。 -/
private lemma contract (a x t : PowerSeries ℚ) (hx : constantCoeff x = 0)
    (ht : constantCoeff t ≠ 0) :
    2 * (a + x * (2 + x * t⁻¹)⁻¹) - x = 2 * a - x ^ 2 * (2 * t + x)⁻¹ := by
  have h1 := PowerSeries.mul_inv_cancel t ht
  have h2 := PowerSeries.mul_inv_cancel (2 + x * t⁻¹) (by norm_num [hx, map_ofNat])
  have h3 : constantCoeff (2 * t + x) ≠ 0 := by norm_num [hx, ht, map_ofNat]
  have he : 2 * (2 + x * t⁻¹)⁻¹ - 1 = (-x) * (2 * t + x)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq h3).mpr
    linear_combination 2 * t * h2 - 2 * x * (2 + x * t⁻¹)⁻¹ * h1
  linear_combination x * he

private def stage (a : ℚ) (t : PowerSeries ℚ) : PowerSeries ℚ := C a - X ^ 2 * t⁻¹

private def H (n k : ℕ) : PowerSeries ℚ := 2 * Utrunc n k + X

private lemma H_zero (n k : ℕ) : constantCoeff (H n k) ≠ 0 := by
  simp only [H, map_add, map_mul, map_ofNat, U_zero, constantCoeff_X]
  positivity

private lemma stage_zero (a : ℚ) (t : PowerSeries ℚ) : constantCoeff (stage a t) = a := by
  simp [stage]

private lemma H_step (n k : ℕ) :
    H (n+1) k = stage (8 * k + 2) (stage (8 * k + 6) (H n (k+1))) := by
  let t := Utrunc n (k+1)
  let b : PowerSeries ℚ := C (4 * (k : ℚ) + 3) + X * (2 + X * t⁻¹)⁻¹
  have ht : constantCoeff t ≠ 0 := by
    rw [show t = Utrunc n (k+1) from rfl, U_zero]
    positivity
  have hb : constantCoeff b ≠ 0 := by
    simp [b]
    positivity
  have inner : 2 * b - X = stage (8 * k + 6) (H n (k+1)) := by
    unfold b
    rw [contract _ _ _ constantCoeff_X ht]
    unfold stage H t
    simp only [map_add, map_mul, map_ofNat]
    ring
  calc
    H (n+1) k = 2 * (C (4 * (k : ℚ) + 1) + (-X) * (2 + (-X) * b⁻¹)⁻¹) - (-X) := by
      simp only [H, Utrunc, b, t, neg_mul, sub_eq_add_neg, neg_neg]
    _ = 2 * C (4 * (k : ℚ) + 1) - (-X) ^ 2 * (2 * b + (-X))⁻¹ :=
      contract _ _ _ (by simp) hb
    _ = _ := by
      rw [← sub_eq_add_neg, inner, neg_sq]
      unfold stage
      simp only [map_add, map_mul, map_ofNat, map_one]
      ring

/-- H 的 Riccati 方程在一次合并后，残差增加一个 X² 因子。 -/
private def residual (a : ℚ) (t : PowerSeries ℚ) : PowerSeries ℚ :=
  2 * X * PowerSeries.derivative ℚ t - C a * t + t ^ 2 + X ^ 2

private lemma residual_step (a : ℚ) (t : PowerSeries ℚ) (ht : constantCoeff t ≠ 0) :
    residual a (stage a t) = X ^ 2 * ((t⁻¹)^2 * residual (a+4) t) := by
  have h := PowerSeries.mul_inv_cancel t ht
  simp only [residual, stage, map_sub, derivative_C, Derivation.leibniz, smul_eq_mul,
    derivative_inv', derivative_pow, derivative_X, map_add, map_ofNat]
  norm_num
  linear_combination X ^ 2 * ((C a + 4) * t⁻¹ - (t * t⁻¹ + 1)) * h

private lemma gain (a : ℚ) (t : PowerSeries ℚ) (ht : constantCoeff t ≠ 0) (m : ℕ)
    (hm : X ^ m ∣ residual (a+4) t) :
    X ^ (2+m) ∣ residual a (stage a t) := by
  rw [residual_step a t ht, pow_add]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hm _)

private lemma depth (n k : ℕ) :
    X ^ (4*n) ∣ residual (8 * k + 2) (H n k) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [H_step, show 4 * (n+1) = 2 + (2 + 4*n) by omega]
    apply gain
    · rw [stage_zero]
      positivity
    rw [show 8 * (k : ℚ) + 2 + 4 = 8 * k + 6 by ring]
    apply gain _ _ (H_zero _ _)
    rw [show 8 * (k : ℚ) + 6 + 4 = 8 * ((↑(k+1) : ℚ)) + 2 by push_cast; ring]
    exact ih (k+1)

private lemma outer (u : PowerSeries ℚ) (hu : constantCoeff u ≠ 0) :
    err (1 + X * u⁻¹) = -(u⁻¹)^2 * residual 2 (2 * u + X) := by
  have h := PowerSeries.mul_inv_cancel u hu
  have d2 : PowerSeries.derivative ℚ 2 = 0 := by
    rw [show (2 : PowerSeries ℚ) = 1 + 1 by norm_num, map_add, derivative_one, add_zero]
  simp only [err, residual, map_add, Derivation.leibniz, smul_eq_mul, derivative_inv',
    derivative_X, derivative_one, d2, map_ofNat]
  linear_combination 4 * (-u⁻¹ + u * u⁻¹ + 1 + X * u⁻¹) * h

theorem identity (m n : ℕ) (hm : m ≤ 4*n) :
    coeff m (sinSeries * cosSeries⁻¹ + cosSeries⁻¹) =
      coeff m (1 + X * (Utrunc n 0)⁻¹) := by
  refine agree _ _ (4*n) ?_ trig_err ?_ m hm
  · simp [sin_zero, cos_zero, constantCoeff_inv]
  · rw [outer _ (by simp [U_zero])]
    apply dvd_mul_of_dvd_right
    simpa only [Nat.cast_zero, mul_zero, zero_add, H] using depth n 0

end

end Gladkovskii

theorem OMA.solution : type_of% @OMA.S_oeis_a000111_c2.main :=
  Gladkovskii.identity
