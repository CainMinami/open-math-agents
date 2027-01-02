-- corrects: oeis-a267484
import Mathlib

/-!
# A267484: Gaussian polynomials [2n+m+1-(m mod 2), m]_q in powers of (1 + q^2) for all m, n

Source: https://oeis.org/A267484
(OEIS entry A267484, Stephen O'Sullivan, 2026-12-15 review of PR #40715.)

Parent statement `statements/oeis-a267484.lean` (PR #40715, no credit line in
the parent statement) formalized only the single instance `m = 4` of the
general comment conjecture:
  `[2n + m + 1 - (m mod 2), m]_q = Sum_{k=0..g(m;n)} a(m;n,k) * (1 + q^2)^k * q^(g(m;n) - k)`
for all `m >= 0` and `n >= 0`, where `g(m;n) = m*n` if `m` is odd and
`(2n + 1)*m/2` if `m` is even, and `a(m;n,k) = [x^k] G(m;n,x)` with
`G(m;n,x) = (d^m/dt^m) G(m;n,t,x) / m! |_(t=0)` and
`G(m;n,t,x) = (1 + t) * Product_{k=1..n+(m - (m mod 2))/2} (1 + t^2 + 2*t*T(k, x/2))`.
(As noted in the review, the OEIS comment's sentence stating the entry is
`m = 2` is a typo for `m = 4`, and the entry's formula line takes the product
to `n + 1` whereas the general prescription takes it to `n + 2` for `m = 4`,
matching the Maple code and the data.)

What is stated here (in `theorem main`):
1. Parent statement verbatim: the displayed identity for `m = 4` and all `n : ℕ`.
2. The full general conjecture for all `m n : ℕ` in `ℚ[q]`.
3. The exact degree bound `(rowPoly m n).natDegree ≤ g m n` for all `m n : ℕ`,
   showing that the finite sum over `k = 0..g(m;n)` captures every nonzero
   coefficient of `rowPoly m n`.
4. The first row `rowPoly 4 0 = -1 + X + X ^ 2`, matching the OEIS example
   `-1, 1, 1`.

Not covered: the Runge-Kutta-Chebyshev stability polynomial derivation from
O'Sullivan (2015).

Credit: @yhay81
-/

namespace OMA.S_oeis_a267484_c2

open Polynomial

/-- The Gaussian polynomial `[N, m]_q`, by the q-Pascal rule. -/
noncomputable def gauss : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, m + 1 => gauss N m + X ^ (m + 1) * gauss N (m + 1)

/-- `T(k, x/2)`, the Chebyshev polynomial of the first kind evaluated at `x/2`. -/
noncomputable def chebHalf (k : ℕ) : ℚ[X] := (Chebyshev.T ℚ k).comp (C (1 / 2 : ℚ) * X)

/-- `G(m;n,t,x) = (1 + t) * Product_{k=1..n+(m - (m mod 2))/2} (1 + t^2 + 2*t*T(k, x/2))`,
a polynomial in `t` with coefficients in `ℚ[x]`. -/
noncomputable def bigG (m n : ℕ) : Polynomial ℚ[X] :=
  (1 + X) * ∏ k ∈ Finset.Icc 1 (n + (m - m % 2) / 2), (1 + X ^ 2 + 2 * X * C (chebHalf k))

/-- The row polynomial `G(m;n,x) = (d^m/dt^m) G(m;n,t,x) / m! |_(t=0)`. -/
noncomputable def rowPoly (m n : ℕ) : ℚ[X] :=
  C ((m.factorial : ℚ)⁻¹) * (derivative^[m] (bigG m n)).eval 0

/-- `g(m;n) = m*n` if `m` is odd and `(2n + 1)*m/2` if `m` is even. -/
def g (m n : ℕ) : ℕ := if m % 2 = 1 then m * n else (2 * n + 1) * m / 2

theorem main :
    (∀ n : ℕ, ∑ k ∈ Finset.range (g 4 n + 1),
        C ((rowPoly 4 n).coeff k) * (1 + X ^ 2) ^ k * X ^ (g 4 n - k) =
      (gauss (2 * n + 5) 4).map (Int.castRingHom ℚ)) ∧
    (∀ m n : ℕ, ∑ k ∈ Finset.range (g m n + 1),
        C ((rowPoly m n).coeff k) * (1 + X ^ 2) ^ k * X ^ (g m n - k) =
      (gauss (2 * n + m + 1 - m % 2) m).map (Int.castRingHom ℚ)) ∧
    (∀ m n : ℕ, (rowPoly m n).natDegree ≤ g m n) ∧
    (rowPoly 4 0 = -1 + X + X ^ 2) := by
  sorry

end OMA.S_oeis_a267484_c2
