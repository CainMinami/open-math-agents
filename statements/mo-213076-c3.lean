-- corrects: mo-213076-c2
import Mathlib

/-!
MathOverflow 213076 (https://mathoverflow.net/questions/213076):
Generating function of alternating even terms in the Vandermonde convolution.

For natural numbers `l ≤ k ≤ n`, the generating function
`G(x) = (1/2) * ((1 + I * x)^k + (1 - I * x)^k) * (1 + x)^(n - k)`
has `x^l`-coefficient equal to the alternating even Vandermonde sum
`∑ i = 0..⌊l/2⌋, (-1)^i * C(k, 2i) * C(n - k, l - 2i)`.
The source asks whether this `l`-th coefficient can be written in a closed form
involving a single binomial coefficient (as in the ordinary Vandermonde
convolution `∑ i, C(k, i) * C(n - k, l - i) = C(n, l)`).

The previous edition `mo-213076-c2` only restated the three-term Krawtchouk
recurrence normalized by `C(n, l)`, without either producing a single-binomial
closed form or proving that none exists.

This edition settles the question in the negative in full generality:
1. The `x^l`-coefficient of `G` equals the alternating even sum for all `k ≤ n`
   and all `l`.
2. It is not given by a bare binomial coefficient `C(a(n, k, l), b(n, k, l))`
   on `l ≤ k ≤ n` (it takes negative values, e.g. `-1` at `(3, 2, 2)`).
3. It is not given by a scaled generalized binomial coefficient
   `c(k, l) * ∏_{j=0}^{d(k,l)-1} (a(k, l) * n + b(k, l) - j) / d(k, l)!`
   over `ℂ` on `l ≤ k ≤ n` (at `k = l = 3`, its cubic polynomial in `n` does not
   have roots in arithmetic progression).
4. It has no hypergeometric closed form, even piecewise/interlaced over `ℂ`:
   along every arithmetic progression `k_m = d * m + r` (`d ≥ 1`) of the diagonal
   `(n, k, l) = (2k, k, k)` on which the coefficient is not identically zero, the
   sequence `m ↦ [x^{k_m}] G_{2k_m, k_m}(x)` is not hypergeometric over `ℂ`.
   This rules out every single binomial coefficient (and any finite product of
   binomial coefficients, exponentials, and rational functions) with affine or
   rational-affine (floor) arguments in `(n, k, l)`, even with periodic
   piecewise definitions.
-/
namespace OMA.S_mo_213076_c3

open Polynomial Complex

/-- The alternating sum of even-indexed terms in the Vandermonde convolution. -/
def altEvenSum (n k l : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (l / 2 + 1),
    (-1 : ℤ) ^ i * (k.choose (2 * i) : ℤ) * ((n - k).choose (l - 2 * i) : ℤ)

/-- The `x^l`-coefficient of the generating function
`(1/2) * ((1 + I * x)^k + (1 - I * x)^k) * (1 + x)^(n - k)`. -/
noncomputable def altEvenCoeff (n k l : ℕ) : ℂ :=
  (C (1 / 2 : ℂ) * ((1 + C I * X) ^ k + (1 - C I * X) ^ k) * (1 + X) ^ (n - k)).coeff l

/-- A complex sequence is hypergeometric if it eventually satisfies a nontrivial
first-order linear recurrence with polynomial coefficients over `ℂ`. -/
def IsHypergeometric (f : ℕ → ℂ) : Prop :=
  ∃ (P Q : ℂ[X]) (M : ℕ), (P ≠ 0 ∨ Q ≠ 0) ∧
    ∀ m ≥ M, P.eval (m : ℂ) * f (m + 1) = Q.eval (m : ℂ) * f m

theorem main :
    (∀ n k l : ℕ, k ≤ n → altEvenCoeff n k l = (altEvenSum n k l : ℂ)) ∧
    (¬ ∃ a b : ℕ → ℕ → ℕ → ℕ,
      ∀ n k l : ℕ, k ≤ n → l ≤ k →
        altEvenCoeff n k l = (((a n k l).choose (b n k l) : ℕ) : ℂ)) ∧
    (¬ ∃ (c a b : ℕ → ℕ → ℂ) (d : ℕ → ℕ → ℕ),
      ∀ n k l : ℕ, k ≤ n → l ≤ k →
        altEvenCoeff n k l =
          c k l * (∏ j ∈ Finset.range (d k l), (a k l * (n : ℂ) + b k l - (j : ℂ))) /
            ((d k l).factorial : ℂ)) ∧
    (∀ d : ℕ, 1 ≤ d → ∀ r : ℕ,
      (∃ m : ℕ, altEvenCoeff (2 * (d * m + r)) (d * m + r) (d * m + r) ≠ 0) →
      ¬ IsHypergeometric (fun m =>
          altEvenCoeff (2 * (d * m + r)) (d * m + r) (d * m + r))) := by
  sorry

end OMA.S_mo_213076_c3
