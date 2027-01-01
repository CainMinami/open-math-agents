-- corrects: mo-326146
import Mathlib

namespace OMA.S_mo_326146_c2

abbrev Point := Fin 4 → ℂ

/-- The ten monomials forming a basis of the quadrics. -/
def quad {R : Type} [CommRing R] (x : Fin 4 → R) : Fin 10 → R :=
  ![x 0 ^ 2, x 1 ^ 2, x 2 ^ 2, x 3 ^ 2, x 0 * x 1, x 0 * x 2,
    x 0 * x 3, x 1 * x 2, x 1 * x 3, x 2 * x 3]

/-- Ordered products of d coordinates span all homogeneous degree d forms.
Repeated monomials do not affect the image of evaluation. -/
def sections (d : ℕ) {n : ℕ} (p : Fin n → Point) :
    ((Fin d → Fin 4) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  Matrix.mulVecLin (Matrix.of fun i m => ∏ j : Fin d, p i (m j))

/-- Distinct projective points represented by nonzero lifts, with the size,
failure of independent conditions and absence of a containing quadric of MO 326146. -/
def admissible (d : ℕ) {n : ℕ} (p : Fin n → Point) : Prop :=
  3 * d + 3 ≤ n ∧ (∀ i, p i ≠ 0) ∧
  (∀ i j (a : ℂ), p i = a • p j → i = j) ∧
  ¬ Function.Surjective (sections d p) ∧
  ∀ c : Fin 10 → ℂ, (∀ i, quad (p i) ⬝ᵥ c = 0) → c = 0

def hasPlane {n : ℕ} (p : Fin n → Point) (k : ℕ) : Prop :=
  ∃ (Z : Finset (Fin n)) (a : Point), k ≤ Z.card ∧ a ≠ 0 ∧
    ∀ i ∈ Z, p i ⬝ᵥ a = 0

/-- https://mathoverflow.net/questions/326146
For each degree the sharp uniform guarantee is three. Even arbitrarily
large admissible sets may have no four points in a plane. -/
theorem main : ∀ d : ℕ,
    (∀ (n : ℕ) (p : Fin n → Point), admissible d p → hasPlane p 3) ∧
    (∀ N : ℕ, ∃ (n : ℕ) (p : Fin n → Point), N ≤ n ∧ admissible d p ∧
      ¬ hasPlane p 4) := by
  sorry

end OMA.S_mo_326146_c2
