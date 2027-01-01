-- corrects: mo-429948
import Mathlib

/-!
MathOverflow 429948 asks for a description of the irrationals left in G,
in particular in terms of their decimal expansions.

For each index i, take the first k with 10^k ≥ 2^(i+2). At k+m decimal
places, x must lie in the same decimal cell as q i or in either neighboring
cell, for arbitrarily large extra precision m and arbitrarily late indices.
The floor convention also covers negative numbers and terminating decimals.
Adjacent cells allow for carries across a decimal boundary.
The criterion uses only decimal prefixes and the given enumeration.

Index i starts at zero for the first rational, and n+1 is the positive
denominator parameter. We allow every surjective list, including repeats.
-/

namespace OMA.S_mo_429948_c2

theorem main : ∀ q : ℕ → ℚ, Function.Surjective q →
    let G : Set ℝ := ⋂ n : ℕ, ⋃ i : ℕ,
      Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
        ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
    ∀ x : ℝ, x ∈ G \ Set.range ((↑) : ℚ → ℝ) ↔
      Irrational x ∧ ∀ m : ℕ, ∃ i ≥ m, ∃ k : ℕ,
        2 ^ (i + 2) ≤ (10 : ℕ) ^ k ∧ 10 ^ k < 10 * 2 ^ (i + 2) ∧
        |⌊(10 : ℝ) ^ (k + m) * x⌋ - ⌊(10 : ℝ) ^ (k + m) * (q i : ℝ)⌋| ≤ 1 := by
  sorry

end OMA.S_mo_429948_c2
