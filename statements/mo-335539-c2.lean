-- corrects: mo-335539
import Mathlib

/-!
# Coefficients of some infinite product power series

https://mathoverflow.net/questions/335539

Negative answer to the first question about run lengths, even for strictly
increasing exponents. The polynomial bound in the separate question about
successive differences is not assumed here. Index zero of f is unused.

Multiplication by (1 - X^i)^t uses the generalized binomial expansion.
The term of order zero is separated out. At degree k all factors with
index greater than k act trivially.
-/

namespace OMA.S_mo_335539_c2

open Filter
noncomputable section

def binomTerm (t : ℝ) (j : ℕ) : ℝ :=
  (∏ r ∈ Finset.range j, ((r : ℝ) - t)) / (j.factorial : ℝ)

def step (p : ℕ → ℝ) (i : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  p k + ∑ j ∈ Finset.range (k / i), binomTerm t (j + 1) * p (k - i * (j + 1))

def partialCoeff (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => if k = 0 then 1 else 0
  | n + 1 => step (partialCoeff f n) (n + 1) (f (n + 1))

def coeff (f : ℕ → ℝ) (k : ℕ) : ℝ := partialCoeff f k k

/-- The half-open intervals starting at s m partition the sequence into
maximal runs. Zero belongs to the nonnegative class. Runs are numbered from zero. -/
def IsRunLengths (a : ℕ → ℝ) (b : ℕ → ℕ) : Prop :=
  ∃ s : ℕ → ℕ, s 0 = 0 ∧ ∀ m,
    0 < b m ∧ s (m + 1) = s m + b m ∧
    (∀ k, s m ≤ k → k < s (m + 1) → (0 ≤ a k ↔ 0 ≤ a (s m))) ∧
    ¬ (0 ≤ a (s (m + 1)) ↔ 0 ≤ a (s m))

/-- A counterexample with every maximal run of length one. -/
theorem main : ∃ (f : ℕ → ℝ) (b : ℕ → ℕ),
    (∀ i, 0 < i → 0 < f i) ∧ StrictMono f ∧ Tendsto f atTop atTop ∧
    IsRunLengths (coeff f) b ∧ (∀ m, b m = 1) ∧ ¬ Tendsto b atTop atTop := by
  sorry

end
end OMA.S_mo_335539_c2
