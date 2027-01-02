import OMAStatements.S_oeis_a234359

-- Reduction oeis-a234359.R1 of A234359 (Sun's conjecture on a^phi(k) + a^(phi(n-k)/2) - 1).
-- The explicit thresholds for a = 2..8 settle the general claim for those bases, so the
-- general claim is reduced to bases a > 8.

namespace OMA.R_oeis_a234359_R1
open OMA.S_oeis_a234359

/-- General statement for bases `a > 8`. -/
def H1 : Prop :=
  ∀ a : ℕ, 8 < a → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N < n → Good a n

/-- Explicit threshold `N(a) = 5` for `a ∈ {2, 3, 4, 5, 6, 8}`. -/
def H2 : Prop :=
  ∀ a ∈ ({2, 3, 4, 5, 6, 8} : Finset ℕ), ∀ n : ℕ, 5 < n → Good a n

/-- Explicit threshold `N(7) = 17`. -/
def H3 : Prop :=
  ∀ n : ℕ, 17 < n → Good 7 n

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_oeis_a234359.main := by
  intro h1 h2 h3
  refine ⟨?_, h2, h3⟩
  intro a ha
  by_cases h8 : 8 < a
  · exact h1 a h8
  · by_cases h7 : a = 7
    · subst h7
      exact ⟨17, by norm_num, h3⟩
    · refine ⟨5, by norm_num, h2 a ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega

end OMA.R_oeis_a234359_R1
