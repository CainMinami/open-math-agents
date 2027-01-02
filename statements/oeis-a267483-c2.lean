-- corrects: oeis-a267483
import Mathlib

/-!
# A267483: Gaussian polynomials `[2n + m + 1 - (m mod 2), m]_q` in powers of `1 + q^2`

Source: https://oeis.org/A267483
(Stephen O'Sullivan, A267483; Wolfdieter Lang clarification of the general `(m, n)` conjecture.)

Parent issue: The parent statement `statements/oeis-a267483.lean` (flagged 2026-12-15;
the parent file carries no `Credit:` header) states only the fixed instance `m = 2` of the
OEIS entry's general conjecture for all `m ≥ 0, n ≥ 0`.

What is stated here (in `theorem main`):
1. Parent statement (`m = 2`) verbatim: for every `n : ℕ`,
   `∑ k ∈ range (g 2 n + 1), C ((rowPoly 2 n).coeff k) * (1 + X ^ 2) ^ k * X ^ (g 2 n - k) = (gauss (2 * n + 3) 2).map (Int.castRingHom ℚ)`.
2. General OEIS A267483 conjecture for all `m, n : ℕ`:
   `∑ k ∈ range (g m n + 1), C ((rowPoly m n).coeff k) * (1 + X ^ 2) ^ k * X ^ (g m n - k) = (gauss (2 * n + m + 1 - m % 2) m).map (Int.castRingHom ℚ)`.
   (Note that for all `m, n : ℕ`, `rowPoly m n` has degree at most `g m n`, and the identity
   follows from Gauss's `q`-binomial theorem together with
   `1 + t^2 + 2 t T_k((q + q⁻¹) / 2) = (1 + t q^k)(1 + t q⁻¹^k)`.)

Not covered: the stability-polynomial application in O'Sullivan's paper referenced by the entry.

Credit: @yhay81
-/

namespace OMA.S_oeis_a267483_c2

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
    (∀ n : ℕ, ∑ k ∈ Finset.range (g 2 n + 1),
        C ((rowPoly 2 n).coeff k) * (1 + X ^ 2) ^ k * X ^ (g 2 n - k) =
      (gauss (2 * n + 3) 2).map (Int.castRingHom ℚ)) ∧
    (∀ m n : ℕ, ∑ k ∈ Finset.range (g m n + 1),
        C ((rowPoly m n).coeff k) * (1 + X ^ 2) ^ k * X ^ (g m n - k) =
      (gauss (2 * n + m + 1 - m % 2) m).map (Int.castRingHom ℚ)) := by
  sorry

end OMA.S_oeis_a267483_c2
