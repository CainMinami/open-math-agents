-- corrects: mo-89047
import Mathlib

open Filter Topology
open scoped ContDiff
namespace OMA.S_mo_89047_c2

/-!
MathOverflow 89047. Are moments alone sufficient for a second-order delta
expansion of the expectation? We test the assertion on countable laws,
which suffice for a negative answer. An atom k has probability p k and
carries the pair Z k. The joint mass of a sample is the product of the
atom probabilities. Dependence is witnessed by a pair of singleton events.
We require all absolute moments of both inputs and even of the transformed
mean at every positive sample size. The quadratic coefficient contracts
the Hessian with the full covariance matrix, including mixed terms.
-/

noncomputable def mass (p : ℕ → ℝ) {n : ℕ} (s : Fin n → ℕ) : ℝ := ∏ i, p (s i)

noncomputable def avg (Z : ℕ → ℝ × ℝ) {n : ℕ} (s : Fin n → ℕ) : ℝ × ℝ :=
  ((∑ i, (Z (s i)).1) / n, (∑ i, (Z (s i)).2) / n)

noncomputable def mean (p : ℕ → ℝ) (Z : ℕ → ℝ × ℝ) : ℝ × ℝ :=
  (∑' k, p k * (Z k).1, ∑' k, p k * (Z k).2)

noncomputable def correction (p : ℕ → ℝ) (Z : ℕ → ℝ × ℝ) (g : ℝ × ℝ → ℝ) : ℝ :=
  let m := mean p Z
  ∑' k, p k * fderiv ℝ (fderiv ℝ g) m (Z k - m) (Z k - m)

noncomputable def expectation (p : ℕ → ℝ) (Z : ℕ → ℝ × ℝ) (g : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑' s : Fin n → ℕ, mass p s * g (avg Z s)

theorem main : ∀ (p : ℕ → ℝ) (Z : ℕ → ℝ × ℝ) (g : ℝ × ℝ → ℝ),
    (∀ k, 0 ≤ p k) → HasSum p 1 →
    (∃ a b : ℝ, (∑' k, if (Z k).1 = a ∧ (Z k).2 = b then p k else 0) ≠
      (∑' k, if (Z k).1 = a then p k else 0) *
      (∑' k, if (Z k).2 = b then p k else 0)) →
    (∀ r : ℕ, Summable (fun k => p k * |(Z k).1| ^ r) ∧
      Summable (fun k => p k * |(Z k).2| ^ r)) →
    ContDiff ℝ ∞ g →
    (∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      Summable (fun s : Fin n → ℕ => mass p s * |g (avg Z s)| ^ r)) →
    Tendsto (fun n : ℕ => (n : ℝ) * (expectation p Z g n - g (mean p Z) -
      correction p Z g / (2 * n))) atTop (𝓝 0) := by sorry

end OMA.S_mo_89047_c2
