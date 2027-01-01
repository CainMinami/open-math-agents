-- corrects: mo-507062
import Mathlib

/-!
Stability of Pontryagin difference, https://mathoverflow.net/questions/507062
The facet description is full-dimensional, irredundant and bounded.
-/
namespace OMA.S_mo_507062_c2

abbrev Point (n : ℕ) := Fin n → ℝ

def poly {n F : ℕ} (A : Fin F → Point n →ₗ[ℝ] ℝ) (b : Fin F → ℝ) : Set (Point n) :=
  {p | ∀ i, A i p ≤ b i}

def diff {n : ℕ} (Y X : Set (Point n)) : Set (Point n) :=
  {s | ∀ x ∈ X, s + x ∈ Y}

def decom {n : ℕ} (Y X : Set (Point n)) : Prop :=
  Y = {p | ∃ x ∈ X, ∃ s ∈ diff Y X, p = x + s}

theorem main : ∀ (n F : ℕ) (A : Fin F → Point n →ₗ[ℝ] ℝ)
    (b : Fin F → ℝ) (X : Set (Point n)),
    (∃ p, ∀ i, A i p < b i) →
    (∀ i, ∃ p, b i < A i p ∧ ∀ j, j ≠ i → A j p ≤ b j) →
    Bornology.IsBounded (poly A b) →
    decom (poly A b) X →
    ∀ t : ℝ, 1 < t → ∃ ε : ℝ, 0 < ε ∧ ∀ s : Fin F → ℝ,
      (∀ i, 0 < s i ∧ s i < ε) →
      decom (poly A (fun i => t * b i * (1 + s i))) X := by sorry

end OMA.S_mo_507062_c2
