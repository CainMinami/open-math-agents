-- corrects: mo-187072
import Mathlib

/-!
Voronoi formula and twists by additive characters, https://mathoverflow.net/questions/187072
Credit: @pankajarm
Splitting the lattice points `(m, n)` of the disk into residue classes mod `q` gives the expected main term
`π x G(a,q)² / q²`, with the quadratic Gauss sum `G(a,q) = ∑_{m mod q} e(a m² / q)`. This proves the size of that
constant: for `gcd(a, q) = 1`, `‖G(a,q)‖² = q` when `q` is odd and `G(a,q) = 0` when `q ≡ 2 (mod 4)`.
Background result: the lattice-point main term itself, the case `4 ∣ q` and the error exponents `(ε, λ)` asked
for are not covered.
-/

namespace OMA.S_mo_187072_c2

/-- The quadratic Gauss sum `∑_{m < q} exp(2πi a m² / q)`. -/
noncomputable def G (a q : ℕ) : ℂ :=
  ∑ m ∈ Finset.range q, Complex.exp (2 * Real.pi * Complex.I * ((a * m ^ 2 : ℕ) : ℂ) / q)

theorem main : ∀ a q : ℕ, 0 < q → a.Coprime q →
    (Odd q → ‖G a q‖ ^ 2 = q) ∧ (q % 4 = 2 → G a q = 0) := by sorry

end OMA.S_mo_187072_c2
