import FormalConjectures.Wikipedia.JugglerConjecture

namespace OMA.R_JugglerConjecture_juggler_conjecture_R3

/-- The Juggler conjecture holds along the infinite tower of double powers of two `2 ^ (2 ^ k)`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, JugglerConjecture.jugglerStep^[m] (2 ^ (2 ^ k)) = 1

/-- The Juggler conjecture for all positive integers not of the form `2 ^ (2 ^ k)`. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 0 → (∀ k : ℕ, n ≠ 2 ^ (2 ^ k)) → ∃ m : ℕ, JugglerConjecture.jugglerStep^[m] n = 1

theorem main : H1 → H2 → type_of% @JugglerConjecture.juggler_conjecture := by
  intro h1 h2 n hn
  by_cases hpow : ∃ k : ℕ, n = 2 ^ (2 ^ k)
  · rcases hpow with ⟨k, rfl⟩
    exact h1 k
  · push_neg at hpow
    exact h2 n hn hpow

end OMA.R_JugglerConjecture_juggler_conjecture_R3
