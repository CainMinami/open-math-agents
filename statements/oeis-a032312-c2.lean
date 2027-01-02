-- corrects: oeis-a032312
import Mathlib

/-!
# OEIS A032312: Gauss congruences for the EGJ transform of `2, 2, 2, …`

Source: https://oeis.org/A032312

A032312 is the "EGJ" (unordered, element, labeled) transform of the constant sequence 2; the entry
gives its e.g.f. as `∏_{k > 0} (1 + x^k/k!)^2` (Andrew Howroyd, Sep 11 2018) and the data
1, 2, 4, 14, 48, 162, 826, 3558, ... Conjecture (Peter Bala, Sep 05 2022, in the entry): the Gauss
congruences `a(n p^k) ≡ a(n p^(k-1)) (mod p^k)` hold for all primes `p` and positive integers
`n, k`.

What was corrected (issue #375446, the same correction as statement PR #14755): the original
edition defined `a(n) = n! [xⁿ] ∏ (1 + 2 x^k/k!)`, which is a different sequence
(1, 2, 2, 14, 18, 62, 566, ... against the entry's 1, 2, 4, 14, 48, 162, 826, ...). This edition
uses the entry's e.g.f.: each factor is `(1 + x^k/k!)^2`. Factors with `k > n` do not affect
`[xⁿ]`, so the product is taken over `k = 1, ..., n`, in `ℚ`. The statement `main` (the Gauss
congruences, with an integer quotient) is unchanged from the original edition.
-/

namespace OMA.S_oeis_a032312_c2

open Polynomial

/-- `a(n) = n! [xⁿ] ∏_{k ≤ n} (1 + x^k / k!)^2`, the e.g.f. of the entry. -/
noncomputable def a (n : ℕ) : ℚ :=
  n.factorial * (∏ k ∈ Finset.range n,
    (1 + C (1 / ((k + 1).factorial : ℚ)) * X ^ (k + 1)) ^ 2 : ℚ[X]).coeff n

/-- The Gauss congruences. -/
theorem main : ∀ p n k : ℕ, p.Prime → 1 ≤ n → 1 ≤ k →
    ∃ z : ℤ, a (n * p ^ k) - a (n * p ^ (k - 1)) = (p : ℚ) ^ k * z := by
  sorry

end OMA.S_oeis_a032312_c2
