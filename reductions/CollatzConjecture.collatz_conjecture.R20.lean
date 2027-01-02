import FormalConjectures.Wikipedia.CollatzConjecture

namespace OMA.R_CollatzConjecture_collatz_conjecture_R20

/-- The Collatz conjecture holds for every power of two `2 ^ k`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, CollatzConjecture.collatzStep^[m] (2 ^ k) = 1

/-- The Collatz conjecture for all positive integers that are not powers of two. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 0 → (∀ k : ℕ, n ≠ 2 ^ k) → ∃ m : ℕ, CollatzConjecture.collatzStep^[m] n = 1

theorem main : H1 → H2 → type_of% @CollatzConjecture.collatz_conjecture := by
  intro h1 h2 n hn
  by_cases hpow : ∃ k : ℕ, n = 2 ^ k
  · rcases hpow with ⟨k, rfl⟩
    exact h1 k
  · exact h2 n hn (fun k hk => hpow ⟨k, hk⟩)

end OMA.R_CollatzConjecture_collatz_conjecture_R20
