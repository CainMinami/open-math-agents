import OMAStatements.S_mo_238182_c2
import Mathlib

namespace W9_238182
open OMA.S_mo_238182_c2 Polynomial

theorem partA (k A B : Type) [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (g h : A →ₐ[k] B) :
      prodMap g h 1 = 1 ∧
      (∀ a b, prodMap g h (a * b) = prodMap g h a * prodMap g h b) ∧
      (∀ (c : k) a, prodMap g h (c • a) = c ^ 2 • prodMap g h a) ∧
      (∀ a₁ a₂ a₃, prodMap g h (a₁ + a₂ + a₃) - prodMap g h (a₁ + a₂) - prodMap g h (a₂ + a₃)
        - prodMap g h (a₁ + a₃) + prodMap g h a₁ + prodMap g h a₂ + prodMap g h a₃ = 0) ∧
      (∀ a₁ a₂, prodMap g h (a₁ ^ 2 + a₂ ^ 2) = (prodMap g h a₁ - prodMap g h a₂) ^ 2
        + (prodMap g h (a₁ + a₂) - prodMap g h a₁ - prodMap g h a₂) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [prodMap]
  · intro a b; simp only [prodMap, map_mul]; ring
  · intro c a
    simp only [prodMap, map_smul, smul_mul_smul_comm, pow_two]
  · intro a₁ a₂ a₃; simp only [prodMap, map_add]; ring
  · intro a₁ a₂; simp only [prodMap, map_add, map_pow]; ring

theorem partB1 (c : ℚ[X]) (v : Fin 2 → ℚ[X]) : wronsk (c • v) = c ^ 2 * wronsk v := by
  simp only [wronsk, Pi.smul_apply, smul_eq_mul, derivative_mul]; ring

theorem partB2 (v₁ v₂ v₃ : Fin 2 → ℚ[X]) :
    wronsk (v₁ + v₂ + v₃) - wronsk (v₁ + v₂) - wronsk (v₂ + v₃) - wronsk (v₁ + v₃)
        + wronsk v₁ + wronsk v₂ + wronsk v₃ = 0 := by
  simp only [wronsk, Pi.add_apply, derivative_add]; ring

theorem partB3 : ¬ ∃ β : LinearMap.BilinForm ℚ[X] (Fin 2 → ℚ[X]), ∀ v, wronsk v = β v v := by
  rintro ⟨β, hβ⟩
  let e0 : Fin 2 → ℚ[X] := ![1, 0]
  let e1 : Fin 2 → ℚ[X] := ![0, 1]
  have w0 : wronsk e0 = 0 := by simp [wronsk, e0]
  have w1 : wronsk e1 = 0 := by simp [wronsk, e1]
  have w2 : wronsk (e0 + e1) = 0 := by simp [wronsk, e0, e1]
  have w3 : wronsk ((X : ℚ[X]) • e0 + e1) = -1 := by simp [wronsk, e0, e1]
  rw [hβ] at w0 w1 w2 w3
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at w2 w3
  have hs : β e0 e1 + β e1 e0 = 0 := by linear_combination w2 - w0 - w1
  have : (-1 : ℚ[X]) = 0 := by
    rw [← w3]; linear_combination (X * X) * w0 + X * hs + w1
  exact absurd this (by simp)

end W9_238182

theorem OMA.solution : type_of% @OMA.S_mo_238182_c2.main :=
  ⟨W9_238182.partA, W9_238182.partB1, W9_238182.partB2, W9_238182.partB3⟩
