import OMAStatements.S_oeis_a386928_c2

-- Reduction oeis-a386928-c2.R1 of A386928: Algebraic rank of elliptic curve y^2 = x^3 + n*x + n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a386928_c2_R1
open OMA.S_oeis_a386928_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 29 ≤ n → ∃ L : ℂ → ℂ, Meromorphic L ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s = (curve n).LSeries s) ∧
      meromorphicOrderAt L 1 = algebraicRank n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 29 ≤ n → ∃ L : ℂ → ℂ, Meromorphic L ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s = (curve n).LSeries s) ∧
      meromorphicOrderAt L 1 = algebraicRank n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a386928_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a386928_c2_R1
