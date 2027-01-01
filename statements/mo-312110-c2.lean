-- corrects: mo-312110
import Mathlib

open scoped Pointwise

namespace OMA.S_mo_312110_c2

/-- The two alternatives are written over the integers to allow signed translates. -/
def triples (n : ℕ) (L : Finset ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (L ×ˢ L ×ˢ L).filter fun (x,y,z) =>
    x < y ∧ y < z ∧ (x + y = z ∨ x + y + z = n)

/-- A positive proportion of L has small integer doubling, uniformly in the density. -/
theorem main : ∀ (c : ℝ) (n ℓ : ℕ) (L : Finset ℤ),
    0 < c → 0 < n → 0 < ℓ → L ⊆ Finset.Icc 1 (↑((n - 1) / 2) : ℤ) →
    L.card = ℓ → (ℓ : ℝ) ≥ c * n → ℓ * (ℓ - 1) < 4 * (triples n L).card →
    ∃ A ⊆ L, ℓ ≤ 8 * A.card ∧ (A + A).card ≤ 144 * A.card := by sorry

end OMA.S_mo_312110_c2
