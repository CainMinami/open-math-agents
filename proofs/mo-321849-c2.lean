import OMAStatements.S_mo_321849_c2
import Mathlib

namespace ParabolaLine
open Polynomial

private lemma natDeg (K : Type) [Field K] (a b : K) : (X ^ 2 - C a * X - C b : K[X]).natDegree = 2 := by
  compute_degree!

private lemma ne_zero' (K : Type) [Field K] (a b : K) : (X ^ 2 - C a * X - C b : K[X]) ≠ 0 := by
  intro h; have := natDeg K a b; rw [h] at this; simp at this

end ParabolaLine

open Polynomial ParabolaLine in
theorem OMA.solution : type_of% @OMA.S_mo_321849_c2.main := by
  intro K _ h2 a b
  set f : K[X] := X ^ 2 - C a * X - C b with hf
  rw [← Ideal.isRadical_iff_quotient_reduced, ← isRadical_iff_span_singleton,
    isRadical_iff_squarefree_of_ne_zero (ne_zero' K a b)]
  constructor
  · intro hsq hD
    -- f = (X - a/2)^2
    have hc : f = (X - C (a / 2)) * (X - C (a / 2)) := by
      set c := a / 2 with hc
      have ha : a = 2 * c := by rw [hc]; field_simp
      have hb : b = -(c ^ 2) := by
        have : (2 * c) ^ 2 + 4 * b = 0 := ha ▸ hD
        have h4 : (2 : K) * 2 * (c ^ 2 + b) = 0 := by linear_combination this
        rcases mul_eq_zero.1 h4 with h | h
        · exact absurd h (mul_ne_zero h2 h2)
        · linear_combination h
      rw [hf, ha, hb]
      simp only [map_mul, map_neg, map_pow, map_ofNat]
      ring
    have hu := hsq (X - C (a / 2)) (hc ▸ dvd_rfl)
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at this
    exact one_ne_zero this
  · intro hD
    apply Polynomial.Separable.squarefree
    rw [separable_def']
    have hd : derivative f = 2 * X - C a := by
      rw [hf]; simp; ring
    refine ⟨C (a ^ 2 + 4 * b)⁻¹ * (-4), C (a ^ 2 + 4 * b)⁻¹ * (2 * X - C a), ?_⟩
    rw [hd]
    have key : (2 * X - C a) * (2 * X - C a) - 4 * f = C (a ^ 2 + 4 * b) := by
      simp only [hf, map_add, map_mul, map_pow, map_ofNat]; ring
    have hinv : C (a ^ 2 + 4 * b)⁻¹ * C (a ^ 2 + 4 * b) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hD, C_1]
    linear_combination (C (a ^ 2 + 4 * b)⁻¹) * key + hinv
