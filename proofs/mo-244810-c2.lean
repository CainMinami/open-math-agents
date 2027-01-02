import OMAStatements.S_mo_244810_c2
import Mathlib

open Polynomial OMA.S_mo_244810_c2

namespace W3aMo244810

theorem xy_zero (x y : ℂ) (hx : 5 * x ^ 4 + 3 * x ^ 2 * y ^ 2 = 0)
    (hy : 2 * x ^ 3 * y + 5 * y ^ 4 = 0) : x = 0 ∧ y = 0 := by
  by_cases hx0 : x = 0
  · subst hx0
    have : y ^ 4 = 0 := by linear_combination hy / 5
    exact ⟨rfl, pow_eq_zero_iff (by norm_num) |>.mp this⟩
  · have h1 : 5 * x ^ 2 + 3 * y ^ 2 = 0 := by
      have : x ^ 2 * (5 * x ^ 2 + 3 * y ^ 2) = 0 := by linear_combination hx
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx0)
    by_cases hy0 : y = 0
    · subst hy0
      have : x ^ 2 = 0 := by linear_combination h1 / 5
      exact absurd (pow_eq_zero_iff (by norm_num) |>.mp this) hx0
    · have h2 : 2 * x ^ 3 + 5 * y ^ 3 = 0 := by
        have : y * (2 * x ^ 3 + 5 * y ^ 3) = 0 := by linear_combination hy
        exact (mul_eq_zero.mp this).resolve_left hy0
      have e1 : y ^ 2 * (25 * y - 6 * x) = 0 := by linear_combination 5 * h2 - 2 * x * h1
      have e2 : 6 * x - 25 * y = 0 := by
        have := (mul_eq_zero.mp e1).resolve_left (pow_ne_zero 2 hy0)
        linear_combination -this
      have e3 : y ^ 2 = 0 := by
        linear_combination (36 * h1 - 5 * (6 * x + 25 * y) * e2) / 3233
      exact absurd (pow_eq_zero_iff (by norm_num) |>.mp e3) hy0

theorem sep : (X ^ 5 + X ^ 3 + 1 : ℂ[X]).Separable := by
  rw [Polynomial.Separable]
  have hd : derivative (X ^ 5 + X ^ 3 + 1 : ℂ[X]) = C 5 * X ^ 4 + C 3 * X ^ 2 := by
    simp only [derivative_add, derivative_X_pow, derivative_one, add_zero]
    norm_num
  rw [hd]
  refine ⟨C (1 / 3233) * (C 3233 + C 180 * X ^ 2 - C 1250 * X ^ 3),
    C (1 / 3233) * (- C 60 - C 661 * X + C 100 * X ^ 2 - C 36 * X ^ 3 + C 250 * X ^ 4), ?_⟩
  have key : (C 3233 + C 180 * X ^ 2 - C 1250 * X ^ 3) * (X ^ 5 + X ^ 3 + 1 : ℂ[X]) +
      (- C 60 - C 661 * X + C 100 * X ^ 2 - C 36 * X ^ 3 + C 250 * X ^ 4) *
        (C 5 * X ^ 4 + C 3 * X ^ 2) = C 3233 := by
    simp only [map_ofNat]
    ring
  calc C (1 / 3233) * (C 3233 + C 180 * X ^ 2 - C 1250 * X ^ 3) * (X ^ 5 + X ^ 3 + 1 : ℂ[X]) +
        C (1 / 3233) * (- C 60 - C 661 * X + C 100 * X ^ 2 - C 36 * X ^ 3 + C 250 * X ^ 4) *
          (C 5 * X ^ 4 + C 3 * X ^ 2)
      = C (1 / 3233) * ((C 3233 + C 180 * X ^ 2 - C 1250 * X ^ 3) * (X ^ 5 + X ^ 3 + 1 : ℂ[X]) +
        (- C 60 - C 661 * X + C 100 * X ^ 2 - C 36 * X ^ 3 + C 250 * X ^ 4) *
          (C 5 * X ^ 4 + C 3 * X ^ 2)) := by ring
    _ = 1 := by rw [key, ← C_mul]; norm_num

end W3aMo244810

theorem OMA.solution : type_of% @OMA.S_mo_244810_c2.main := by
  refine ⟨?_, ?_, ?_, W3aMo244810.sep, ?_⟩
  · intro x y z
    simp only [F, h]
    ring
  · intro x y u
    simp only [F, h]
    ring
  · intro x y z
    constructor
    · rintro ⟨-, hz, hx, hy⟩
      obtain ⟨h1, h2⟩ := W3aMo244810.xy_zero x y hx hy
      exact ⟨h1, h2, by linear_combination hz / 2⟩
    · rintro ⟨rfl, rfl, rfl⟩
      simp [h]
  · intro x y hy
    simp only [h, eval_add, eval_pow, eval_X, eval_one]
    field_simp
