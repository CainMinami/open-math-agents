-- corrects: mo-418877
import Mathlib

/-!
# Mutual information for the reciprocal binary channel

https://mathoverflow.net/questions/418877

We address the boxed chain with the specified transition probability. Each
step of `trials` adds an independent Bernoulli(p) to the input. The initial
input is either zero or k according to a further independent Bernoulli(p).
Thus the first position has n independent unit weights, and the last has
just one weight n. The entropy difference uses natural logarithms. The
suprema are separate maxima by continuity on the compact parameter interval.
-/

namespace OMA.S_mo_418877_c2

/-- Expectation of f at j plus a binomial random variable with m trials. -/
noncomputable def trials (p : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => f j
  | m + 1, j => (1 - p) * trials p f m j + p * trials p f m (j + 1)

/-- Probability of output zero given input j. -/
noncomputable def q (j : ℕ) : ℝ := 1 / (j + 5 : ℝ)

noncomputable def average (n k : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  (1 - p) * trials p f (n - k) 0 + p * trials p f (n - k) k

noncomputable def information (n k : ℕ) (p : ℝ) : ℝ :=
  Real.binEntropy (average n k p q) - average n k p (Real.binEntropy ∘ q)

noncomputable def capacity (n k : ℕ) : ℝ :=
  sSup (information n k '' Set.Icc 0 1)

theorem main : ∀ n k : ℕ, 1 ≤ k → k < n → capacity n k ≤ capacity n (k + 1) := by
  sorry

end OMA.S_mo_418877_c2
