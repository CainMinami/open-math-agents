import OMAStatements.S_oeis_a259776_c2

-- Reduction oeis-a259776-c2.R1 of A259776: Number A(n,k) of permutations p of [n] with no fixed points and displacement of elements restricted by k: 1 <= |p(i)-i| <= k, squa
-- Credit: @adavidzh

namespace OMA.R_oeis_a259776_c2_R1
open OMA.S_oeis_a259776_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 0 < k →
      HasRecurrence k ((2 ^ k + (2 * k).choose k) / 2) 0 ∧
        ∀ r N : ℕ, HasRecurrence k r N → (2 ^ k + (2 * k).choose k) / 2 ≤ r

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 0 < k →
      HasRecurrence k ((2 ^ k + (2 * k).choose k) / 2) 0 ∧
        ∀ r N : ℕ, HasRecurrence k r N → (2 ^ k + (2 * k).choose k) / 2 ≤ r

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a259776_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a259776_c2_R1
