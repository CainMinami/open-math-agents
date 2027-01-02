-- corrects: oeis-a221701
import Mathlib

/-!
# A221701: Let K be a local ring with a principal maximal ideal J of nilpotent degree 2 with |K/J|>2; a(n) = number of D-invariant ideals in the ring R_n(K,J).

Source: https://oeis.org/A221701

Conjecture recorded in the FORMULA section (R. J. Mathar, Mar 17 2016):
(n+4)*(127*n^2 -82004*n +181245)*a(n) +(127*n^3 +983454*n^2 +469493*n -5725578)*a(n-1)
+2*(-3556*n^3 -1976261*n^2 +1650923*n +5023392)*a(n-2)
+8*(2*n-3)*(1143*n^2 +332375*n -209308)*a(n-3)=0.

What was corrected (issue #352139, recorded report #129624): the original edition read the
recurrence with the entry's offset 2, and the merged disproof refutes it at n = 5. The recurrence was
fitted with the terms numbered from 0 (data 8, 36, 160, 696, ... read as b(0), b(1), b(2), ...), that
is with b(n) = a(n + 2), and in that numbering it holds on all the data. This edition states the
conjecture in that reading: the four terms are a(n + 2), a(n + 1), a(n), a(n - 1) (that is b(n),
b(n-1), b(n-2), b(n-3)), for every n ≥ 3 (exactly the range in which b(n - 3) is defined). The
definitions of f and a (the entry's formula, offset 2) and all coefficients are unchanged.

Conventions (unchanged):
* The sequence has offset 2 (data 8, 36, 160, 696, 2978, 12592, ...); it is rendered through the
  explicit formula of the entry's MAPLE program
  `f:=(n,s)->(2*s*n-s-3*n+1)*binomial(2*n-2,n-1)-(4/n)*binomial(2*n,n-2)+2^(2*n-1);`
  `[seq(f(n,2),n=2..40)];` (the Maxima program of the entry is the same formula), a(n) = f(n, 2).
* Binomial coefficients are `Nat.choose`; the natural number subtractions `2 * n - 2`, `n - 1`,
  `n - 2` and `2 * n - 1` are exact for n ≥ 2. The value is computed in `ℚ`, where `4/n` is the
  ordinary field division.
* The identity is stated in `ℚ`, with the natural number `n` cast to `ℚ`.
-/

namespace OMA.S_oeis_a221701_c2

/-- The two-parameter formula of the Maple program of the entry. -/
def f (n s : ℕ) : ℚ :=
  (2 * (s : ℚ) * (n : ℚ) - (s : ℚ) - 3 * (n : ℚ) + 1) * ((2 * n - 2).choose (n - 1) : ℚ)
    - (4 / (n : ℚ)) * ((2 * n).choose (n - 2) : ℚ) + 2 ^ (2 * n - 1)

/-- A221701 (offset 2): a(n) = f(n, 2). -/
def a (n : ℕ) : ℚ := f n 2

/-- Mathar's recurrence of order 3, with the terms numbered from 0 (b(n) = a(n + 2)),
for every `n ≥ 3`. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    ((n : ℚ) + 4) * (127 * (n : ℚ) ^ 2 - 82004 * (n : ℚ) + 181245) * a (n + 2)
      + (127 * (n : ℚ) ^ 3 + 983454 * (n : ℚ) ^ 2 + 469493 * (n : ℚ) - 5725578) * a (n + 1)
      + 2 * (-3556 * (n : ℚ) ^ 3 - 1976261 * (n : ℚ) ^ 2 + 1650923 * (n : ℚ) + 5023392)
        * a n
      + 8 * (2 * (n : ℚ) - 3) * (1143 * (n : ℚ) ^ 2 + 332375 * (n : ℚ) - 209308) * a (n - 1)
      = 0 := by
  sorry

end OMA.S_oeis_a221701_c2
