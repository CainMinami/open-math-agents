import OMAStatements.S_oeis_a349464

-- Reduction oeis-a349464.R1 of A349464: The c_i coefficients of the standard form decomposition of U(1,X), the Ulam sequence starting with 1, X in the ordered abelian gro
-- Credit: @adavidzh

namespace OMA.R_oeis_a349464_R1
open OMA.S_oeis_a349464

/-- First half. -/
def H1 : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), S.Nonempty → IsUX S → IsStd S a b c d →
      ∀ T : ℕ → Set ℕ, (∀ n, 2 ≤ n → IsUlam n (T n)) →
        ∀ k n : ℕ, 3 < n → ∀ m : ℤ, 1 ≤ m → m ≤ c k * n + d k + 1 →
          ((∃ u ∈ T n, (u : ℤ) = m) ↔
            ∃ i ≤ k, a i * n + b i ≤ m ∧ m ≤ c i * n + d i)

/-- Second half. -/
def H2 : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), ¬ S.Nonempty → IsUX S → IsStd S a b c d →
      ∀ T : ℕ → Set ℕ, (∀ n, 2 ≤ n → IsUlam n (T n)) →
        ∀ k n : ℕ, 3 < n → ∀ m : ℤ, 1 ≤ m → m ≤ c k * n + d k + 1 →
          ((∃ u ∈ T n, (u : ℤ) = m) ↔
            ∃ i ≤ k, a i * n + b i ≤ m ∧ m ≤ c i * n + d i)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a349464.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro S a b c d
  by_cases hc : S.Nonempty
  · exact @h1 S a b c d hc
  · exact @h2 S a b c d hc

end OMA.R_oeis_a349464_R1
