-- corrects: arxiv-2509.01602
import Mathlib

/-!
# The Hecke recursion for symmetric-power traces of Satake parameters

Source: https://arxiv.org/abs/2509.01602, the Satake parameter computations behind Lemma 3.5.
Credit: @pankajarm

This is a background result; the equidistribution conjecture for newforms on Y_q (the site
question, proved in the paper under GRH) is not covered. For a determinant-one pair a b = 1 in a
commutative ring, the trace h_n(a, b) = a^n + a^(n-1) b + ... + b^n of the n-th symmetric power
satisfies the Hecke recursion (a + b) h_(n+1) = h_(n+2) + h_n for every n (so λ(p) λ(p^(n+1)) =
λ(p^(n+2)) + λ(p^n) for the Hecke eigenvalues), and h_n is the full sum of the monomials a^i b^(n-i).
-/

namespace OMA.S_arxiv_2509_01602_c2

/-- h_n(a, b), the complete homogeneous symmetric polynomial of degree n in a and b. -/
def h {R : Type} [CommRing R] (a b : R) : ℕ → R
  | 0 => 1
  | n + 1 => a ^ (n + 1) + b * h a b n

theorem main : ∀ {R : Type} [CommRing R] (a b : R), a * b = 1 →
    (∀ n : ℕ, (a + b) * h a b (n + 1) = h a b (n + 2) + h a b n) ∧
      ∀ n : ℕ, h a b n = ∑ i ∈ Finset.range (n + 1), a ^ i * b ^ (n - i) := by
  sorry

end OMA.S_arxiv_2509_01602_c2
