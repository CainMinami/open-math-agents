-- corrects: mo-279520
import Mathlib

/-!
MathOverflow 279520. Why does evaluating the Cipolla polynomials at 1
give the Lambert expansion? We take as data the classical Cipolla expansion
and its differential recurrence. A j is the signed, factorial-normalized
polynomial (-1)^(j-1) P_j / j! for j ≥ 1, with A 0 = X - 1.
Thus the rational Q_j of the question is (-1)^(j+1) (A j).eval 1.
Remainders are multiplied by log(n)^m before taking limits.
-/
namespace OMA.S_mo_279520_c2

open Filter Polynomial Real
open scoped Topology
noncomputable section

def primeRatio (n : ℕ) : ℝ := (Nat.nth Nat.Prime (n - 1) : ℝ) / n

def cipolla (A : ℕ → ℚ[X]) (m : ℕ) (x : ℝ) : ℝ :=
  x + ∑ j ∈ Finset.range (m + 1), aeval (log x) (A j) / x ^ j

theorem main : ∀ (A : ℕ → ℚ[X]), A 0 = X - 1 →
    (∀ j : ℕ, derivative (A (j+1)) = derivative (A j) - C (j : ℚ) * A j) →
    (∀ m : ℕ, Tendsto (fun n : ℕ =>
      (primeRatio n - cipolla A m (log n)) * (log n)^m) atTop (𝓝 0)) →
    ∃ W : ℕ → ℝ, (∀ᶠ n : ℕ in atTop, W n ≤ -1 ∧ W n * exp (W n) = -exp 1 / n) ∧
      ∀ m : ℕ, Tendsto (fun n : ℕ =>
        (primeRatio n - (-W n - ∑ j ∈ Finset.range m,
          (((-1 : ℚ)^(j+2) * (A (j+1)).eval 1 : ℚ) : ℝ) / (W n)^(j+1))) *
          (log n)^m) atTop (𝓝 0) := by sorry

end
end OMA.S_mo_279520_c2
