-- corrects: mo-483862
import Mathlib

/-!
# Unit balls of real-valued non-archimedean norms on ℝ trivial on ℚ

A valuation subring A is a subring containing x or its inverse for each x.
The extra ring-theoretic condition says that adjoining *any* element outside
A already generates ℝ, even using just monomials with coefficients in A.
The full ring gives the trivial norm. The other fibers consist of all
positive real powers of any one representative.
-/

namespace OMA.S_mo_483862_c2

open scoped NNReal

def TrivialOnQ (v : Valuation ℝ ℝ≥0) : Prop :=
  ∀ q : ℚ, q ≠ 0 → v (q : ℝ) = 1

def Admissible (A : ValuationSubring ℝ) : Prop :=
  (∀ q : ℚ, (q : ℝ) ∈ A) ∧
  ∀ x : ℝ, x ∉ A → ∀ y : ℝ, ∃ n : ℕ, ∃ a : A, (a : ℝ) * x ^ n = y

theorem main :
    (∀ A : ValuationSubring ℝ, Admissible A ↔
      ∃ v : Valuation ℝ ℝ≥0, TrivialOnQ v ∧ v.valuationSubring = A) ∧
    (∀ v w : Valuation ℝ ℝ≥0, v.valuationSubring = w.valuationSubring ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, (v x : ℝ) ^ c = (w x : ℝ)) ∧
    (∀ v : Valuation ℝ ℝ≥0, TrivialOnQ v → ∀ c : ℝ, 0 < c →
      ∃ w : Valuation ℝ ℝ≥0, TrivialOnQ w ∧ w.valuationSubring = v.valuationSubring ∧
        ∀ x : ℝ, (v x : ℝ) ^ c = (w x : ℝ)) := by sorry

end OMA.S_mo_483862_c2
