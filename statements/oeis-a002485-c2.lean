-- corrects: oeis-a002485
import Mathlib

/-!
# A002485: integral identities with nonnegative integrands for the convergents to π

Source: https://oeis.org/A002485 (comment by Alexander R. Povolotsky, Apr 09 2012).
OEIS data are licensed under CC BY-SA 4.0.

Let `p_n / q_n` be the `n`-th continued fraction convergent to `π` (numerators A002485 and
denominators A002486). The comment reads: "K. S. Lucas found, by brute-force search, ... several
different variants of integral identities which relate each of several first Pi convergents
(A002485(n)/A002486(n)) to Pi.
(-1)^n*(Pi-A002485(n)/A002486(n)) = (1/abs(i)*2^j)*Integral_{x=0..1}
(x^l*(1-x)^m*(k+(k+i)*x^2)/(1+x^2)) dx where {i, j, k, l, m} are some integers".
The identities are those of K. S. Lucas, "Approximations to π derived from integrals with
nonnegative integrands", Amer. Math. Monthly 116 (2009) 166-172; for example
π - 333/106 = (1/530) ∫₀¹ x⁵(1-x)⁶(197+462x²)/(1+x²) dx (i = 265, j = 1, k = 197, l = 5, m = 6).

What was corrected (review issue #187160, following the earlier review of #38042): the previous
edition `oeis-a002485` let `j` range over `ℤ` and put no sign condition on `k` and `k + i`; with
`j = -2` and `l = m = 0` every rational on either side of `π` has such a representation, so the
statement said nothing about the convergents. Here, as in Lucas's identities, `j` is a natural
number and the integrand is nonnegative through nonnegative coefficients `0 ≤ k` and `0 ≤ k + i`.
The scaling `1 / (|i| * 2^j)`, the integrand, the indexing (`convs n` is OEIS term `n + 2`, an even
shift) and the quantifier over all `n` are unchanged.

Credit: corrected statement: @TataSatyaPratheek (the correction is the one proposed in the review
report of #187160).
-/

namespace OMA.S_oeis_a002485_c2

theorem main :
    ∀ n : ℕ, ∃ (i k : ℤ) (j l m : ℕ), i ≠ 0 ∧ 0 ≤ k ∧ 0 ≤ k + i ∧
      ((-1 : ℝ) ^ n) * (Real.pi - (GenContFract.of Real.pi).convs n) =
        (1 / (|(i : ℝ)| * (2 : ℝ) ^ j)) *
          ∫ x in (0 : ℝ)..1,
            x ^ l * (1 - x) ^ m * ((k : ℝ) + ((k + i : ℤ) : ℝ) * x ^ 2) / (1 + x ^ 2) := by
  sorry

end OMA.S_oeis_a002485_c2
