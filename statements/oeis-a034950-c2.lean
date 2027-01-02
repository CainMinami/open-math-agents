-- corrects: oeis-a034950
import Mathlib

/-!
# A034950: Expansion of eta(8z)*eta(16z)*theta_3(2z)

Source: https://oeis.org/A034950
Credit: @pankajarm

## The entry
Name: Expansion of eta(8z)*eta(16z)*theta_3(2z). Offset 0; data 1, 2, 0, 0, 1, -2, 0, 0, -4, -2, 0, 0, -3, ...
Formula (Michael Somos, Feb 18 2015): a(4*n + 2) = a(4*n + 3) = 0.
Example lines: G.f. = 1 + 2*x + x^4 - 2*x^5 - ... and G.f. = q + 2*q^3 + q^9 - 2*q^11 - ..., so a(n) is the coefficient
of q^(2n+1), where q = exp(2*pi*i*z).
Conjecture (Vaclav Kotesovec, Sep 25 2026): Sum_{k=1..n} a(k)^2 ~ c * n^(3/2), where c = 0.787...

## What is stated
This is BACKGROUND to the conjecture, not the conjecture: the vanishing formula of Somos, for all `n`, from the expansion
in the name. In powers of `q` the name is
`q * Prod_{m>=1} (1 - q^(8m)) (1 - q^(16m)) * (1 + 2 * Sum_{m>=1} q^(2m^2))`.
`trunc N` is the polynomial with the product and the sum cut at `m <= N`, and `a n` is the coefficient of `q^(2n+1)`
in `trunc (2n+1)`. The theorem says:
1. the cut does no harm: for every `N >= 2n+1` the coefficient of `q^(2n+1)` in `trunc N` is `a n`, so that `a n` is the
   coefficient in the infinite expansion;
2. `a 0, ..., a 12` are the first 13 terms of the entry;
3. `a (4n+2) = 0` and `a (4n+3) = 0` for all `n`.

Not covered: the conjecture of Kotesovec with its constant 0.787..., and the other formulas of the entry (eta quotient,
Euler transform, products of Ramanujan theta functions, relations to A080963, A072068 and A072069).

## How it is settled
The product has only exponents divisible by 8, and `2m^2` is 0 or 2 modulo 8. So after the factor `q` only exponents 1 and 3
modulo 8 occur, while `2(4n+2)+1` and `2(4n+3)+1` are 5 and 7 modulo 8. Elementary.

## Earlier work
The parent oeis-a034950 states Kotesovec's conjecture with an unspecified positive constant and with the coefficient of `q^n`
in place of the index of the entry. The missing constant was reported by CydeWeys in review issue 236616 and confirmed by
jswiergo and Cameron-Lyons; the change of index was noted by Cameron-Lyons. The vanishing formula is due to Somos.
-/

namespace OMA.S_oeis_a034950_c2

open Polynomial

/-- The expansion of eta(8z)*eta(16z)*theta_3(2z) in powers of `q`, with product and sum cut at `m ≤ N`. -/
noncomputable def trunc (N : ℕ) : ℤ[X] :=
  X * (∏ m ∈ Finset.Icc 1 N, (1 - X ^ (8 * m)) * (1 - X ^ (16 * m))) *
    (1 + 2 * ∑ m ∈ Finset.Icc 1 N, X ^ (2 * m ^ 2))

/-- A034950, offset 0: the coefficient of `q^(2n+1)`. -/
noncomputable def a (n : ℕ) : ℤ := (trunc (2 * n + 1)).coeff (2 * n + 1)

/-- The coefficients do not depend on the cut, they begin as in the entry, and `a(4n+2) = a(4n+3) = 0`. -/
theorem main :
    (∀ n N : ℕ, 2 * n + 1 ≤ N → (trunc N).coeff (2 * n + 1) = a n) ∧
    (List.range 13).map a = [1, 2, 0, 0, 1, -2, 0, 0, -4, -2, 0, 0, -3] ∧
    (∀ n : ℕ, a (4 * n + 2) = 0 ∧ a (4 * n + 3) = 0) := by
  sorry

end OMA.S_oeis_a034950_c2
