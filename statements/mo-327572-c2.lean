-- corrects: mo-327572
import Mathlib

/-!
What is the right basis of solutions of the Picard-Fuchs equation of the Legendre family around 0?
https://mathoverflow.net/questions/327572
Credit: @pankajarm
Background result: Fricke's function `ρ` and the constant `4 log 2`. With `a n = (C(2n,n)/4ⁿ)²` (the coefficients of
`Ω₁ = ₂F₁(1/2,1/2;1;λ)`) and `c n = 4 (H_{2n} - H_n)`, this proves the coefficient recursion of `L Ω₁ = 0`, and
the coefficient form of `L ρ = 4 Ω₁ - 8 (1 - λ) Ω₁'` for `ρ = ∑ a n c n λⁿ` (the equation that makes
`Ω₁ log λ + ρ` a solution; that reduction is the standard Frobenius computation, not formalized), and
`c n → 4 log 2`. Why the period basis is `πΩ₁`, `-4i log 2 Ω₁ - iΩ₂` (the lattice claim) is not covered.
-/

namespace OMA.S_mo_327572_c2

/-- `a n = (C(2n, n) / 4ⁿ)²`. -/
def a (n : ℕ) : ℚ := ((Nat.centralBinom n : ℚ) / 4 ^ n) ^ 2

/-- `c n = 4 (H_{2n} - H_n)`. -/
def c (n : ℕ) : ℚ := 4 * (harmonic (2 * n) - harmonic n)

theorem main :
    (a 0 = 1 ∧ ∀ n : ℕ, 4 * ((n : ℚ) + 1) ^ 2 * a (n + 1) = (2 * (n : ℚ) + 1) ^ 2 * a n) ∧
    (∀ n : ℕ, 4 * ((n : ℚ) + 1) ^ 2 * (a (n + 1) * c (n + 1)) - (2 * (n : ℚ) + 1) ^ 2 * (a n * c n) =
      (8 * (n : ℚ) + 4) * a n - 8 * ((n : ℚ) + 1) * a (n + 1)) ∧
    c 0 = 0 ∧
    Filter.Tendsto (fun n : ℕ => (c n : ℝ)) Filter.atTop (nhds (4 * Real.log 2)) := by sorry

end OMA.S_mo_327572_c2
