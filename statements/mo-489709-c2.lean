-- corrects: mo-489709
import Mathlib

/-!
Finite-Dvoretzky theorem variant with codomain of prespecified dimension.
Source https://mathoverflow.net/questions/489709

For D ≥ 5, choose a prime p ≥ √k and 1 ≤ m ≤ p. The dimension
is at most ⌊k/m⌋ + mp. Taking p of order √k and m of order k^(1/4)
gives O(k^(3/4)), uniformly in the ambient dimension.
-/
namespace OMA.S_mo_489709_c2

theorem main : ∀ (k : ℕ), 0 < k → ∀ (D : ℝ), 1 < D →
    ∃ N : ℕ, 0 < N ∧ N ≤ k ∧
      (5 ≤ D → ∀ p m : ℕ, p.Prime → k ≤ p * p → 0 < m → m ≤ p →
        N ≤ k / m + m * p) ∧
      ∀ n : ℕ, 0 < n → ∀ u : Fin k → EuclideanSpace ℝ (Fin n),
        Function.Injective u →
        ∃ φ : Fin k → (Fin N → ℝ), Function.Injective φ ∧
          ∀ x y, dist (u x) (u y) ≤ dist (φ x) (φ y) ∧
            dist (φ x) (φ y) ≤ D * dist (u x) (u y) := by sorry

end OMA.S_mo_489709_c2
