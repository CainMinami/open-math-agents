-- corrects: oeis-a259457
import Mathlib

/-!
# A259457 (from higher-order arithmetic progressions): Mathar's three-term recurrence

Source: https://oeis.org/A259457  (N. J. A. Sloane, Jun 30 2015, after K. Dienger, "Beiträge zur Lehre von den
arithmetischen und geometrischen Reihen höherer Ordnung", Rastatt 1910; the claim is the first line of the FORMULA
section, "Conjecture: ..." by R. J. Mathar, Jul 15 2015)
Credit: @pankajarm
Earlier work: the recurrence was conjectured by R. J. Mathar (Jul 15 2015). The entry later records, without proof, the
closed form a(n) = (n+3)!*(n+2)*(n+1)*(n+3)*(3*n+8)/96 and a first-order recurrence (Georg Fischer, Dec 06 2024), from
which Mathar's recurrence follows by algebra; no printed proof is cited in the entry. The parent statement
oeis-a259457 took Fischer's closed form as the DEFINITION of a(n), so that the recurrence became a polynomial identity
about that formula and said nothing about the sequence the entry defines. Here a(n) is defined as the entry defines
it (by its programs: a coefficient of a product of linear forms), and the closed form has to be proved.

## The claim, in the source's words
> Conjecture: 3*n*a(n) +(-3*n^2-19*n-44)*a(n-1) -2*(n+2)^2*a(n-2)=0. - R. J. Mathar, Jul 15 2015

The entry (offset 0; data 3, 66, 1050, 15300, 220500, 3245760, ...) has no definition in words beyond its name; the
sequence is defined by its programs:
> rX[n_, a_, d_] := n*a + (n-1)*n/2*d;
> A259457[n_] := Product[rX[i, a, d], {i, 1, n+3}] // SeriesCoefficient[#, {d, 0, 2}]& //
>    SeriesCoefficient[#, {a, 0, n+1}]&;   Table[A259457[n], {n, 0, 17}]
(Mathematica, J.-F. Alcover after R. J. Mathar; Mathar's Maple program is the same with n shifted by one: product over
i = 1..n+2, coefficient of d^2 a^n, printed for n = 1..25.)

## What is stated
`rX i` is the linear form i*a + (i-1)*i/2*d, as a polynomial in d whose coefficients are polynomials in a over ℚ
(type `Polynomial (Polynomial ℚ)`: the outer variable `X` is d, the inner variable `X` is a).
`a n`, for n ≥ 0 (offset 0), is the coefficient of a^(n+1) d^2 in the product of rX i over i = 1, ..., n+3: first the
coefficient of d^2 (`.coeff 2`), then in it the coefficient of a^(n+1) (`.coeff (n + 1)`). So a 0 = 3, a 1 = 66,
a 2 = 1050, as in the DATA.
`main` is Mathar's recurrence, in ℚ, for every n ≥ 2, which is every n for which a(n), a(n-1), a(n-2) are all terms
of the sequence (for n ≥ 2 the natural-number subtractions n - 1 and n - 2 are the true ones). Example, n = 2:
6*1050 - 94*66 - 32*3 = 0. Nothing is claimed for n < 2.
-/

namespace OMA.S_oeis_a259457_c2

open Polynomial

/-- The linear form rX(i, a, d) = i*a + (i-1)*i/2*d of the entry's programs, as a polynomial in d (outer variable)
with coefficients in ℚ[a] (inner variable). -/
noncomputable def rX (i : ℕ) : Polynomial (Polynomial ℚ) :=
  C (C (i : ℚ) * X) + C (C (((i : ℚ) - 1) * (i : ℚ) / 2)) * X

/-- A259457 (offset 0): a(n) is the coefficient of a^(n+1) d^2 in the product of rX(i, a, d) over i = 1..n+3. -/
noncomputable def a (n : ℕ) : ℚ :=
  ((∏ i ∈ Finset.Icc 1 (n + 3), rX i).coeff 2).coeff (n + 1)

/-- Mathar's conjectured recurrence 3*n*a(n) + (-3*n^2-19*n-44)*a(n-1) - 2*(n+2)^2*a(n-2) = 0, for all n ≥ 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    3 * (n : ℚ) * a n + (-3 * (n : ℚ) ^ 2 - 19 * (n : ℚ) - 44) * a (n - 1) -
      2 * ((n : ℚ) + 2) ^ 2 * a (n - 2) = 0 := by sorry

end OMA.S_oeis_a259457_c2
