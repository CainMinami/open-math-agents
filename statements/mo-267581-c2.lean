-- corrects: mo-267581
import Mathlib

/-!
High dimensional analogue of Ramanujan's pi formula, https://mathoverflow.net/questions/267581
Credit: @pankajarm
Dwork family `F = Σ xᵢ^n - nλ Π xᵢ` on `ℂ^n`, `n ≥ 2` (the question's `n = 4` and `n = 6`). `main` gives the
singular locus explicitly: a nonzero `x` satisfies `F(x) = 0` and `∂F/∂xᵢ (x) = 0` for all `i` iff
`x = c • ζ` with `c ≠ 0`, every `ζᵢ^n = 1` and `λ Π ζᵢ = 1`.
Background result: "singular" here is the hypersurface notion; the question's singular K3 / Calabi-Yau
members (maximal Picard number) and `1/π` formulas are not covered.
-/

namespace OMA.S_mo_267581_c2

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ (l : ℂ) (x : Fin n → ℂ),
    (x ≠ 0 ∧ ∑ i, x i ^ n = n * l * ∏ i, x i ∧
      ∀ i, (n : ℂ) * x i ^ (n - 1) = n * l * ∏ j ∈ Finset.univ.erase i, x j) ↔
    ∃ c : ℂ, c ≠ 0 ∧ ∃ ζ : Fin n → ℂ, (∀ i, ζ i ^ n = 1) ∧ l * ∏ i, ζ i = 1 ∧ x = c • ζ := by sorry

end OMA.S_mo_267581_c2
