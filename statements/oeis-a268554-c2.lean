-- corrects: oeis-a268554
import Mathlib

/-!
# Diagonal of `1 / ((1 - w - u v)(1 - x y - x z - y z))` (OEIS A268554)

Source: https://oeis.org/A268554
Credit: @ivillar, @yhay81

OEIS A268554 (offset 0, data `1, 36, 6300, 1552320, 445945500, ...`) is defined as the diagonal
of the rational function `1 / ((1 - w - u v)(1 - x y - x z - y z))`, i.e. the coefficient of
`(w u v x y z)^{2n}` in the geometric-series expansion `(∑_k (w + u v)^k) (∑_m (x y + x z + y z)^m)`.

What was defective in parent `oeis-a268554`: the parent defined `a(n)` directly by Vaclav
Kotesovec's closed-form formula `(4n)! (3n)! / ((n!)^3 ((2n)!)^2)` rather than from the
rational-function diagonal, reducing R. J. Mathar's recurrence to an 11-line factorial identity
without ever connecting `a(n)` to the diagonal definition.

This corrected edition defines `diagA n` directly as the `[w^{2n} u^{2n} v^{2n} x^{2n} y^{2n} z^{2n}]`
diagonal coefficient of `1 / ((1 - w - u v)(1 - x y - x z - y z))` (via `MvPolynomial (Fin 3) ℚ`
for each factor) and states:
1. Vaclav Kotesovec's closed form `diagA n = (4n)! (3n)! / ((n!)^3 ((2n)!)^2)` for all `n : ℕ`;
2. R. J. Mathar's recurrence for `diagA` for all `n ≥ 1`.

Not covered: Vaclav Kotesovec's asymptotic `a(n) ~ 2^(4n - 3/2) * 3^(3n + 1/2) / (Pi^(3/2) * n^(3/2))`.
-/

namespace OMA.S_oeis_a268554_c2

open MvPolynomial

/-- The first factor polynomial `w + u * v` in `ℚ[w, u, v]`. -/
noncomputable def P1 : MvPolynomial (Fin 3) ℚ := X 0 + X 1 * X 2

/-- The second factor polynomial `x * y + x * z + y * z` in `ℚ[x, y, z]`. -/
noncomputable def P2 : MvPolynomial (Fin 3) ℚ := X 0 * X 1 + X 0 * X 2 + X 1 * X 2

/-- The multi-index `(2n, 2n, 2n)` on `Fin 3`. -/
noncomputable def diagIdx (n : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![2 * n, 2 * n, 2 * n]

/-- A268554(n): the `[w^{2n} u^{2n} v^{2n} x^{2n} y^{2n} z^{2n}]` diagonal coefficient of
`1 / ((1 - w - u v)(1 - x y - x z - y z))`. -/
noncomputable def diagA (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (4 * n + 1), coeff (diagIdx n) (P1 ^ k)) *
  (∑ m ∈ Finset.range (3 * n + 1), coeff (diagIdx n) (P2 ^ m))

/-- Kotesovec's closed form and Mathar's recurrence derived from the rational-function diagonal. -/
theorem main :
    (∀ n : ℕ, diagA n =
      ((4 * n).factorial : ℚ) * ((3 * n).factorial : ℚ) /
        ((n.factorial : ℚ) ^ 3 * ((2 * n).factorial : ℚ) ^ 2)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (n : ℚ) ^ 3 * (2 * (n : ℚ) - 1) * diagA n -
        6 * (4 * (n : ℚ) - 1) * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) - 2) * (4 * (n : ℚ) - 3) *
          diagA (n - 1) = 0) := by
  sorry

end OMA.S_oeis_a268554_c2
