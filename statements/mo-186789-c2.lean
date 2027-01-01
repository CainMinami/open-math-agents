-- corrects: mo-186789
import Mathlib

/-!
# Can Zagier's trick be applied to `x⁴ + y⁴ + z⁴`?
Source: https://mathoverflow.net/questions/186789, asked by Y. Zhao.

The asker notes that no integer solution of `x⁴ + y⁴ + 1 = z²` is known other than the trivial
ones, and recalls an idea of Don Zagier about Euler's conjecture: if
`z⁴ - x⁴ - y⁴ = R² - Q S` with `Q`, `R`, `S` homogeneous quadratic polynomials over `ℚ`, then the
conic `Q = 0` is tangent to the quartic `z⁴ = x⁴ + y⁴` at four points, and parametrizing `Q = 0`
by binary quadratic forms in `p, q` makes `z⁴ - x⁴ - y⁴` a square. The question is: "Can the same
trick be applied to `x⁴ + y⁴ + z⁴`?", that is, are there homogeneous quadratic `Q`, `R`, `S` over
`ℚ` with `x⁴ + y⁴ + z⁴ = R² - Q S`? The asker tried to find a suitable `Q` and failed.

The earlier statement mo-186789 only checked that `x⁴ + y⁴ + 1 = z²` has no solution with
`1 ≤ x, y ≤ 100`, a finite check on the Diophantine equation instead of the question asked.

How `main` matches the question.
* `Q`, `R`, `S` range over all polynomials in `ℚ[x, y, z]` (`x = X 0`, `y = X 1`, `z = X 2`) that
  are homogeneous of degree 2 in Mathlib's sense (`MvPolynomial.IsHomogeneous`), which is exactly
  the set of rational ternary quadratic forms, the zero form and degenerate forms included.
* `main` asserts the polynomial identity `x⁴ + y⁴ + z⁴ = R² - Q S` in `ℚ[x, y, z]`, the identity at
  the heart of the trick (the asker's "suitable `Q`"). Using the trick also needs `Q = 0` to be
  parametrizable over `ℚ` (a smooth conic with a rational point); such extra requirements only
  make the existence harder, so the trick applies to `x⁴ + y⁴ + z⁴` only if `main` holds, and a
  refutation of `main` rules out every variant (`Q` smooth, with a rational point, tangent at
  four points).
* The coefficient of `x⁴ + y⁴ + z⁴` is `1`, as in the source. A representation of `μ² F`
  reduces to one of `F` (divide `R`, `Q` and `S` by `μ`). A representation of `λ F` with `λ` not
  a rational square does not give the trick, since along `Q = 0` it only makes `F = R² / λ`; e.g.
  `2 (x⁴ + y⁴ + z⁴) = (x² + y² + z²)² - (x + y + z)(x + y - z)(x - y + z)(-x + y + z)`.
* `main` says nothing about integer solutions of `x⁴ + y⁴ + 1 = z²`; that problem is not
  addressed here.
Prior work: Zagier's identity is reported in N. D. Elkies, "On A⁴ + B⁴ + C⁴ = D⁴",
Math. Comp. 51 (1988), 825–835, and discussed in A. Malter, D. Schleicher, D. Zagier, "New looks
at old number theory", Amer. Math. Monthly 120 (2013), 243–264. On MathOverflow, joro commented
that he found a `Q` of genus 1 and suspected a suitable `Q` exists; the asker replied that he
could not find one. No answer to this exact question was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_186789_c2

open MvPolynomial

/-- Zagier's trick applies to `x⁴ + y⁴ + z⁴`: there are rational ternary quadratic forms `Q`, `R`,
`S` (homogeneous polynomials of degree 2 in `ℚ[x, y, z]`) with `x⁴ + y⁴ + z⁴ = R² - Q S` as
polynomials. -/
theorem main : ∃ Q R S : MvPolynomial (Fin 3) ℚ,
    Q.IsHomogeneous 2 ∧ R.IsHomogeneous 2 ∧ S.IsHomogeneous 2 ∧
    X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 = R ^ 2 - Q * S := by
  sorry

end OMA.S_mo_186789_c2
