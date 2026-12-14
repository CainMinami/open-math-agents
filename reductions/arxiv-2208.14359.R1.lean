import OMAStatements.S_arxiv_2208_14359
import Mathlib

namespace OMA.R_arxiv_2208_14359_R1

open Filter OMA.S_arxiv_2208_14359

/-- Cubic case: logarithmically normalized rational-approximation divergence
`|a - A_n/B_n| * B_n^2 * log B_n → ∞` for every real algebraic number `a` of degree `3`. -/
def H1 : Prop :=
  ∀ a : ℝ, IsAlgebraic ℚ a → (minpoly ℚ a).natDegree = 3 →
    ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
      Tendsto (approximation A B) atTop (nhds a) →
        Tendsto (fun n : ℕ =>
          |a - approximation A B n| * (B n : ℝ) ^ 2 * Real.log (B n : ℝ))
          atTop atTop

/-- Higher-degree case: logarithmically normalized rational-approximation divergence for every
real algebraic number `a` of degree at least `4`. -/
def H2 : Prop :=
  ∀ a : ℝ, IsAlgebraic ℚ a → 4 ≤ (minpoly ℚ a).natDegree →
    ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
      Tendsto (approximation A B) atTop (nhds a) →
        Tendsto (fun n : ℕ =>
          |a - approximation A B n| * (B n : ℝ) ^ 2 * Real.log (B n : ℝ))
          atTop atTop

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_14359.main := by
  intro h1 h2 a halg hdeg A B hB htend
  by_cases h3 : (minpoly ℚ a).natDegree = 3
  · exact h1 a halg h3 A B hB htend
  · exact h2 a halg (by omega) A B hB htend

end OMA.R_arxiv_2208_14359_R1
