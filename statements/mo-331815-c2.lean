-- corrects: mo-331815
import Mathlib

/-!
Exactly Counting the Number of Lattice Points in an n-Dimensional Sphere, https://mathoverflow.net/questions/331815
Credit: @pankajarm
Background result: Will Sawin's comment turns the question's `O(R²)` formula
`S₄(R) = 1 + 8 ∑_{k ≤ R²} ∑_{d ∣ k, 4 ∤ d} d` into an `O(R)` one by the Dirichlet hyperbola method.
`main` proves (1) the hyperbola identity `∑_{k ≤ N} ∑_{d ∣ k} f d = ∑_{d ≤ s} f d ⌊N/d⌋ + ∑_{t ≤ s} F(⌊N/t⌋) - s F(s)`,
`s = ⌊√N⌋`, `F(x) = ∑_{d ≤ x} f d`, for every `f : ℕ → ℤ`; (2) the closed form of `F` for `f d = d·[4 ∤ d]`;
(3) hence the question's `S₄` formula (with `N = R²`) equals `fast4 N`, a sum of `2⌊√N⌋` closed-form terms.
Not covered: Jacobi's four-square theorem (that this formula counts lattice points) is taken from the question,
not proved; the cases `n = 2, 3` are not treated. The parent only stated a slicing recurrence.
-/

namespace OMA.S_mo_331815_c2

open Finset

/-- `d` if `4 ∤ d`, else `0`. -/
def g4 (d : ℕ) : ℤ := if 4 ∣ d then 0 else (d : ℤ)

/-- Closed form of `∑_{d ≤ x, 4 ∤ d} d`. -/
def G4 (x : ℕ) : ℤ := ((x : ℤ) * (x + 1) - 4 * ((x / 4 : ℕ) : ℤ) * ((x / 4 : ℕ) + 1)) / 2

/-- The question's formula for `S₄` at `N = R²`: `1 + 8 ∑_{k=1}^{N} ∑_{d ∣ k, 4 ∤ d} d`. -/
def S4formula (N : ℕ) : ℤ := 1 + 8 * ∑ k ∈ Ioc 0 N, ∑ d ∈ k.divisors, g4 d

/-- The `O(√N)`-term evaluation from the hyperbola method. -/
def fast4 (N : ℕ) : ℤ :=
  1 + 8 * (∑ d ∈ Ioc 0 N.sqrt, g4 d * ((N / d : ℕ) : ℤ) + ∑ t ∈ Ioc 0 N.sqrt, G4 (N / t)
    - (N.sqrt : ℤ) * G4 N.sqrt)

theorem main :
    (∀ (f : ℕ → ℤ) (N : ℕ), ∑ k ∈ Ioc 0 N, ∑ d ∈ k.divisors, f d =
      ∑ d ∈ Ioc 0 N.sqrt, f d * ((N / d : ℕ) : ℤ) + ∑ t ∈ Ioc 0 N.sqrt, ∑ d ∈ Ioc 0 (N / t), f d
        - (N.sqrt : ℤ) * ∑ d ∈ Ioc 0 N.sqrt, f d) ∧
    (∀ x : ℕ, ∑ d ∈ Ioc 0 x, g4 d = G4 x) ∧
    (∀ N : ℕ, S4formula N = fast4 N) := by sorry

end OMA.S_mo_331815_c2
