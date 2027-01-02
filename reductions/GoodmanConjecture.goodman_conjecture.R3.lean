import FormalConjectures.Wikipedia.GoodmanConjecture

namespace OMA.R_GoodmanConjecture_goodman_conjecture_R3

/-- Normalization reduction: proving Goodman's conjecture for `p`-valent normalized functions
with `b₁ ∈ {0, 1}` implies it for all `p`-valent normalized functions. -/
def H1 : Prop :=
  (∀ (f : ℂ → ℂ) (p n : ℕ), GoodmanConjecture.IsPValent f p →
      GoodmanConjecture.IsNormalized f → p < n →
      (GoodmanConjecture.coeff f 1 = 0 ∨ GoodmanConjecture.coeff f 1 = 1) →
      ‖GoodmanConjecture.coeff f n‖ ≤ GoodmanConjecture.goodmanBound f p n) →
    ∀ (f : ℂ → ℂ) (p n : ℕ), GoodmanConjecture.IsPValent f p →
      GoodmanConjecture.IsNormalized f → p < n →
      ‖GoodmanConjecture.coeff f n‖ ≤ GoodmanConjecture.goodmanBound f p n

/-- Goodman's conjecture restricted to functions whose first Taylor coefficient is `0` or `1`. -/
def H2 : Prop :=
  ∀ (f : ℂ → ℂ) (p n : ℕ), GoodmanConjecture.IsPValent f p →
    GoodmanConjecture.IsNormalized f → p < n →
    (GoodmanConjecture.coeff f 1 = 0 ∨ GoodmanConjecture.coeff f 1 = 1) →
    ‖GoodmanConjecture.coeff f n‖ ≤ GoodmanConjecture.goodmanBound f p n

theorem main : H1 → H2 → type_of% @GoodmanConjecture.goodman_conjecture := by
  intro h1 h2
  exact h1 h2

end OMA.R_GoodmanConjecture_goodman_conjecture_R3
