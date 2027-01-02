import OMAStatements.S_mo_463784_c2
import Mathlib

namespace Y6_463784
open OMA.S_mo_463784_c2 PowerSeries

noncomputable def q : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 1) (1 - evalNegHom (exp ℚ))

lemma q_coeff (n : ℕ) : coeff n q = (-1) ^ n / (n + 1).factorial := by
  simp only [q, coeff_mk, map_sub, evalNegHom, coeff_rescale, coeff_exp, coeff_one]
  simp [pow_succ]
  ring

lemma q0 : constantCoeff q ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, q_coeff]; norm_num

lemma td_q : td * q = 1 := PowerSeries.inv_mul_cancel q q0
lemma td_inv : td⁻¹ = q := by
  have h : constantCoeff td ≠ 0 := by
    intro h
    have := congrArg constantCoeff td_q
    simp [h] at this
  rw [PowerSeries.inv_eq_iff_mul_eq_one h, mul_comm]; exact td_q

lemma Xq : X * q = 1 - evalNegHom (exp ℚ) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, map_sub, evalNegHom, coeff_rescale, coeff_exp]; simp
  | succ n => rw [coeff_succ_X_mul, q, coeff_mk]

lemma part1 : td * (1 - evalNegHom (exp ℚ)) = X ∧ coeff 0 td = 1 ∧ coeff 1 td = 1 / 2 ∧ coeff 2 td = 1 / 12 ∧
      coeff 3 td = 0 ∧ ∀ n, coeff n td⁻¹ = (-1) ^ n / (n + 1).factorial := by
  have h (n : ℕ) := congrArg (coeff n) td_q
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_zero,
    q_coeff, coeff_one] at h0 h1 h2 h3
  norm_num [Nat.factorial] at h0 h1 h2 h3
  have e0 : coeff 0 td = 1 := by simpa using h0
  simp only [h0] at h1 h2 h3
  refine ⟨?_, e0, by linarith, by linarith, by linarith, fun n => by rw [td_inv, q_coeff]⟩
  rw [← Xq, mul_left_comm, td_q, mul_one]

lemma part2 (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (i : A →ₗ[ℚ] B) (l : A)
      (hi : ∀ a b, i a * i b = i (a * b * l))
      (r : ℚ) (c₁ c₂ : A) (C₁ C₂ C₃ : B)
      (h1 : C₁ = i ((chTd r c₁ c₂ l).coeff 0))
      (h2 : (1 / 2 : ℚ) • (C₁ ^ 2 - 2 * C₂) = i ((chTd r c₁ c₂ l).coeff 1))
      (h3 : (1 / 6 : ℚ) • (C₁ ^ 3 - 3 * C₁ * C₂ + 3 * C₃) = i ((chTd r c₁ c₂ l).coeff 2)) :
        C₁ = i (algebraMap ℚ A r) ∧
        C₂ = i ((r * (r + 1) / 2) • l - c₁) ∧
        C₃ = i (c₁ ^ 2 - 2 * c₂ - (r + 1) • (c₁ * l) + (r * (r + 1) * (r + 2) / 6) • l ^ 2) := by
  have k0 : (chTd r c₁ c₂ l).coeff 0 = r • (1 : A) := by
    simp [chTd, Finset.sum_range_succ, td_inv, q_coeff, Algebra.algebraMap_eq_smul_one, Polynomial.coeff_zero_eq_eval_zero]
  have k (n : ℕ) : (chTd r c₁ c₂ l).coeff n = ∑ k ∈ Finset.range 4, (coeff k q) • (l ^ k *
      ((if n = k then r • (1:A) else 0) + (if n = k + 1 then c₁ else 0) +
        (if n = k + 2 then (1/2:ℚ) • (c₁ ^ 2 - 2 * c₂) else 0))) := by
    unfold chTd
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff, td_inv]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : (Polynomial.C (algebraMap ℚ A r) + Polynomial.C c₁ * Polynomial.X
      + Polynomial.C ((1 / 2 : ℚ) • (c₁ ^ 2 - 2 * c₂)) * Polynomial.X ^ 2) * (Polynomial.C (coeff k q • l ^ k) * Polynomial.X ^ k)
      = Polynomial.C ((coeff k q • l ^ k) * r • (1:A)) * Polynomial.X ^ k
        + Polynomial.C ((coeff k q • l ^ k) * c₁) * Polynomial.X ^ (k+1)
        + Polynomial.C ((coeff k q • l ^ k) * (1 / 2 : ℚ) • (c₁ ^ 2 - 2 * c₂)) * Polynomial.X ^ (k+2) := by
      rw [Algebra.algebraMap_eq_smul_one]
      simp only [Polynomial.C_mul]
      ring
    rw [e]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    simp only [mul_add, smul_add, smul_mul_assoc, mul_ite, mul_zero, smul_ite, smul_zero]
  have k1 : (chTd r c₁ c₂ l).coeff 1 = c₁ - (r / 2) • l := by
    rw [k]; simp [Finset.sum_range_succ, q_coeff, Nat.factorial]
    module
  have k2 : (chTd r c₁ c₂ l).coeff 2 = (1/2:ℚ) • c₁ ^ 2 - c₂ - (1/2 : ℚ) • (c₁ * l) + (r / 6) • l ^ 2 := by
    rw [k]; simp [Finset.sum_range_succ, q_coeff, Nat.factorial, mul_comm l c₁, two_mul]
    module
  rw [k0] at h1
  rw [k1] at h2
  rw [k2] at h3
  have hs : C₁ ^ 2 = i ((r ^ 2) • l) := by
    rw [pow_two, h1, hi]; congr 1; simp [smul_smul, pow_two]
  have h2' : C₂ = i ((r * (r + 1) / 2) • l - c₁) := by
    have e : C₂ = (1/2:ℚ) • C₁ ^ 2 - (1 / 2 : ℚ) • (C₁ ^ 2 - 2 * C₂) := by rw [two_mul]; module
    rw [e, h2, hs, ← map_smul, ← map_sub]; congr 1; module
  have hc : C₁ ^ 3 = i ((r ^ 3) • l ^ 2) := by
    rw [pow_succ, hs, h1, hi]; congr 1
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, pow_two]
    module
  have hp : C₁ * C₂ = i ((r ^ 2 * (r + 1) / 2) • l ^ 2 - r • (c₁ * l)) := by
    rw [h2', h1, hi]; congr 1
    simp only [smul_mul_assoc, one_mul, sub_mul, pow_two]
    module
  refine ⟨by rw [h1, Algebra.algebraMap_eq_smul_one], h2', ?_⟩
  have e : C₃ = (2:ℚ) • ((1 / 6 : ℚ) • (C₁ ^ 3 - 3 * C₁ * C₂ + 3 * C₃)) - (1/3:ℚ) • C₁ ^ 3 + C₁ * C₂ := by
    have : C₁ ^ 3 - 3 * C₁ * C₂ + 3 * C₃ = C₁ ^ 3 - (3:ℚ) • (C₁ * C₂) + (3:ℚ) • C₃ := by
      simp only [Algebra.smul_def, map_ofNat]; ring
    rw [this]; module
  rw [e, h3, hc, hp, ← map_smul, ← map_smul, ← map_sub, ← map_add]; congr 1
  rw [two_mul]; module

end Y6_463784

theorem OMA.solution : type_of% @OMA.S_mo_463784_c2.main :=
  ⟨Y6_463784.part1, fun A B _ _ _ _ i l hi r c₁ c₂ C₁ C₂ C₃ => Y6_463784.part2 A B i l hi r c₁ c₂ C₁ C₂ C₃⟩
