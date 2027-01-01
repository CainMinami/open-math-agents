-- corrects: mo-220752
import Mathlib

/-!
Outline of Generic Separable Banach Spaces don't have a Schauder Basis, https://mathoverflow.net/questions/220752
Credit: @pankajarm
Construction of the topology (partial answer). A separable Banach space is coded by a seminorm on the
countable `ℚ`-space `c₀₀(ℚ) = ℕ →₀ ℚ` (complete the quotient), as in Godefroy and Saint Raymond. We prove
that these seminorms form a closed subset of `c₀₀(ℚ) → ℝ` with the product topology, hence a Polish
space, and that the codes that are norms form a `Gδ` subset of it. That a generic code has no Schauder
basis (the density part) is not covered.
-/

namespace OMA.S_mo_220752_c2

/-- The countable `ℚ`-vector space `c₀₀(ℚ)`. -/
abbrev C00 := ℕ →₀ ℚ

/-- Seminorm codes: subadditive and `ℚ`-absolutely homogeneous real functions on `c₀₀(ℚ)`. -/
def Codes : Set (C00 → ℝ) :=
  {N | (∀ x y, N (x + y) ≤ N x + N y) ∧ ∀ (q : ℚ) x, N (q • x) = |(q : ℝ)| * N x}

/-- Codes that are norms. -/
def NormCodes : Set (C00 → ℝ) := {N | N ∈ Codes ∧ ∀ x, x ≠ 0 → 0 < N x}

theorem main : IsClosed Codes ∧ PolishSpace Codes ∧ IsGδ NormCodes := by
  sorry

end OMA.S_mo_220752_c2
