import OMAStatements.S_oeis_a242247_c2

-- Reduction oeis-a242247-c2.R1 of A242247: Maximal k <= n^2 + 1 such that every Goldbach representation of 2*k = p+q contains at least one prime from the set {prime(1), prim
-- Credit: @adavidzh

namespace OMA.R_oeis_a242247_c2_R1
open OMA.S_oeis_a242247_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 3 ≤ n → (a n : ℝ) < (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 3 ≤ n → (a n : ℝ) < (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a242247_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a242247_c2_R1
