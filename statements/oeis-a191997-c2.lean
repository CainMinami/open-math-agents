-- corrects: oeis-a191997
import Mathlib

/-!
# A191997: Denominators of partial products of a Hardy-Littlewood constant.

Source: https://oeis.org/A191997

The entry defines r(n) := 2*product(1-1/(p(j)-1)^2, j=2..n) and says: "The limit r(n),
n->infinity, approximately 1.3203236, is the constant C(f_1,f_2)" of Hardy and Littlewood for
the polynomials x and x + 2, i.e. 2 * product_{p > 2} (1 - 1/(p - 1)^2).

What was corrected (review issue #292875, following #175479): the previous edition `oeis-a191997`
defined `twinPrimeConstant` without the factor 2 that its own docstring, the partial products and
the entry all have, so its limit was half the source's constant and the merged disproof only uses
that. Here `twinPrimeConstant` is `2 * ∏' p : Nat.Primes, …`; `prime`, `partialProduct` and
`main` are unchanged.
-/

namespace OMA.S_oeis_a191997_c2

/-- The `j`th prime, with the OEIS indexing `p(1) = 2`. -/
noncomputable def prime (j : ℕ) : ℕ :=
  Nat.nth Nat.Prime (j - 1)

/-- The OEIS partial product
`r(n) = 2 * product_{j=2..n} (1 - 1 / (p(j) - 1)^2)`. -/
noncomputable def partialProduct (n : ℕ) : ℝ :=
  2 * ∏ j ∈ Finset.Icc 2 n, (1 - (1 / ((prime j : ℝ) - 1)) ^ 2)

/-- The limiting Hardy--Littlewood twin-prime constant
`2 * product_{p > 2} (1 - 1 / (p - 1)^2)`. -/
noncomputable def twinPrimeConstant : ℝ :=
  2 * ∏' p : Nat.Primes,
    if (p : ℕ) = 2 then 1
    else 1 - (1 / (((p : ℕ) : ℝ) - 1)) ^ 2

/-- The source's assertion that the partial products converge to the
Hardy--Littlewood constant for the polynomials `x` and `x + 2`. -/
theorem main :
    Filter.Tendsto partialProduct Filter.atTop (nhds twinPrimeConstant) := by
  sorry

end OMA.S_oeis_a191997_c2
