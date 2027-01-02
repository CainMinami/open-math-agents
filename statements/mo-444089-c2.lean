-- corrects: mo-444089
import Mathlib

/-!
Finding an F_q-point on one specific intersection of quadrics, https://mathoverflow.net/questions/444089
Credit: @pankajarm
This is a partial answer. For a finite field `K` of characteristic not 2 and nonzero `a₁, …, aₙ`, `main` proves:
(1) the points of `I : yᵢ² - y₀² = aᵢ` correspond exactly to the tuples of nonzero `uᵢ` (namely `uᵢ = yᵢ - y₀`) for which
`aᵢ/uᵢ - uᵢ` does not depend on `i`, via `y₀ = (aᵢ/uᵢ - uᵢ)/2`, `yᵢ = (aᵢ/uᵢ + uᵢ)/2`; (2) for `n = 1` the point
`((a - 1)/2, (a + 1)/2)` lies on `I`, and `I` has exactly `q - 1` points, in bijection with `Kˣ`. So for `n = 1` the
question is fully answered by an explicit formula. A polynomial-time algorithm for `n ≥ 2` is not covered, and
the case where some `aᵢ = 0` is left out. The assumption `√-1 ∈ K` is not needed for what is proved.
-/

namespace OMA.S_mo_444089_c2

theorem main : ∀ (K : Type) [Field K] [Fintype K], ringChar K ≠ 2 →
    (∀ (n : ℕ) (a : Fin n → K), (∀ i, a i ≠ 0) → ∀ (y₀ : K) (y : Fin n → K),
      (∀ i, y i ^ 2 - y₀ ^ 2 = a i) ↔
        ∃ u : Fin n → K, (∀ i, u i ≠ 0) ∧ (∀ i k, a i / u i - u i = a k / u k - u k) ∧
          (∀ i, y₀ = (a i / u i - u i) / 2 ∧ y i = (a i / u i + u i) / 2)) ∧
    (∀ a : K, a ≠ 0 →
      ((a + 1) / 2) ^ 2 - ((a - 1) / 2) ^ 2 = a ∧
      Nat.card {p : K × K // p.2 ^ 2 - p.1 ^ 2 = a} = Fintype.card K - 1) := by sorry

end OMA.S_mo_444089_c2
