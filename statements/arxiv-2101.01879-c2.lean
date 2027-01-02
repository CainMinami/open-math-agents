-- corrects: arxiv-2101.01879
import Mathlib

/-!
# The Bernoulli distributions of weight 1 and 2 satisfy the distribution relation

Source: https://arxiv.org/abs/2101.01879
Credit: @pankajarm; E. E. Eischen (An introduction to Eisenstein measures), after Mazur.

Background result. For `k ≥ 1`, level `N ≥ 1` and rational `a`, put
`E k N a = N^(k-1) B_k(a/N) / k` with `B_k` the Bernoulli polynomial (Mathlib's
`Polynomial.bernoulli`). We prove, for `k = 1` and `k = 2`, every `N, M ≥ 1` and every rational
`a`, the distribution relation `∑_{j<M} E k (N M) (a + j N) = E k N a`, which is what makes
these Bernoulli distributions into the `p`-adic distributions behind Eisenstein measures.
Higher `k`, the regularization to a measure, and the open challenges of the paper's last section
are not covered.
-/

namespace OMA.S_arxiv_2101_01879_c2

/-- The Bernoulli distribution `E_k` at level `N`, evaluated at `a`. -/
noncomputable def E (k N : ℕ) (a : ℚ) : ℚ :=
  (N : ℚ) ^ (k - 1) * (Polynomial.bernoulli k).eval (a / N) / k

theorem main :
    ∀ N M : ℕ, 0 < N → 0 < M → ∀ a : ℚ,
      (∑ j ∈ Finset.range M, E 1 (N * M) (a + j * N) = E 1 N a) ∧
      (∑ j ∈ Finset.range M, E 2 (N * M) (a + j * N) = E 2 N a) := by
  sorry

end OMA.S_arxiv_2101_01879_c2
