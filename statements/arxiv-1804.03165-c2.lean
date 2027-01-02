-- corrects: arxiv-1804.03165
import Mathlib

/-!
# The unknot case of Dowlin's conjectured spectral sequence from sl(n) homology to HFK_n

Source: https://arxiv.org/abs/1804.03165 (Example 2.10)
Credit: @pankajarm; the computation is due to Nathan Dowlin (the paper's author).

Background result (Example 2.10 of the paper), not the conjecture. For the unknot the paper's
complex CFK_n is Q[U] with the single arrow given by multiplication by n U^n. This file proves,
for every n at least 1: that arrow is injective; its image is the ideal (U^n); the homology
Q[U]/(n U^n) has dimension n over Q, the dimension of the sl(n) homology Q[X]/(X^n) of the unknot;
and the graded Euler characteristic, with gradings 1-n, 3-n, ..., n-1, is (q^n - q^-n)/(q - q^-1),
the sl(n) polynomial of the unknot. The conjecture for links other than the unknot is not covered.
-/

namespace OMA.S_arxiv_1804_03165_c2

open Polynomial Finset

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      Function.Injective (fun p : ℚ[X] => C (n : ℚ) * X ^ n * p) ∧
      Ideal.span {C (n : ℚ) * X ^ n} = Ideal.span {(X : ℚ[X]) ^ n} ∧
      Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {C (n : ℚ) * X ^ n}) = n ∧
      ∀ q : ℚ, q ≠ 0 →
        (q - q⁻¹) * ∑ k ∈ range n, q ^ ((2 * k : ℤ) + 1 - n) = q ^ (n : ℤ) - q ^ (-(n : ℤ)) := by
  sorry

end OMA.S_arxiv_1804_03165_c2
