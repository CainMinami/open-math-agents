-- corrects: arxiv-1912.06327
import Mathlib

/-!
# A Glaeser-type necessary condition for nonnegative C² extension on the line

Source: https://arxiv.org/abs/1912.06327
Credit: @pankajarm; the question (nonnegative `C^m` extension for `m ≥ 2`) is from Fushuai Jiang.

We prove, for `n = 1` and `m = 2` (in the form: `F` twice differentiable with `|F''| ≤ M`):
if `f` on a set `E ⊆ ℝ` has a nonnegative extension `F` of this kind, then (i) `F'(x)² ≤ 2 M F(x)`
everywhere (Glaeser's inequality) and (ii) `√f` is Lipschitz on `E` with constant `√(M / 2)`, a
condition stated in terms of `f` and `E` only; in particular `f(y) ≤ (M / 2) (y - x)²` when
`x, y ∈ E` and `f(x) = 0`. This is a partial answer: it gives a necessary condition only;
a necessary and sufficient criterion for `m ≥ 2` (or `n ≥ 2`) is not covered.
-/

namespace OMA.S_arxiv_1912_06327_c2

theorem main : ∀ (E : Set ℝ) (f F : ℝ → ℝ) (M : ℝ),
    Differentiable ℝ F → Differentiable ℝ (deriv F) → (∀ y, |deriv (deriv F) y| ≤ M) →
    (∀ y, 0 ≤ F y) → (∀ x ∈ E, F x = f x) →
    (∀ x, deriv F x ^ 2 ≤ 2 * M * F x) ∧
    (∀ x ∈ E, ∀ y ∈ E, |Real.sqrt (f x) - Real.sqrt (f y)| ≤ Real.sqrt (M / 2) * |x - y|) ∧
    (∀ x ∈ E, ∀ y ∈ E, f x = 0 → f y ≤ M / 2 * (y - x) ^ 2) := by
  sorry

end OMA.S_arxiv_1912_06327_c2
