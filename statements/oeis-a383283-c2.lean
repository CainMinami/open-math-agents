-- corrects: oeis-a383283
import Mathlib

/-!
OEIS A383283, Jwalin Bhatt's conjecture. The sequence starts at index k = 0.
Only fractions with positive denominator count. The seed 1/0 serves solely
in the recurrence for the regular continued fraction of π.
-/

namespace OMA.S_oeis_a383283_c2

def IsRecordLow (k : ℕ) : Prop :=
  ∀ j < k, |Real.cos (k : ℝ) ^ k| < |Real.cos (j : ℝ) ^ j|

noncomputable def completeQuotient : ℕ → ℝ
  | 0 => Real.pi
  | n + 1 => (Int.fract (completeQuotient n))⁻¹

noncomputable def digit (n : ℕ) : ℕ := ⌊completeQuotient n⌋₊

def combine (u v : ℕ × ℕ) (c : ℕ) : ℕ × ℕ :=
  (u.1 + c * v.1, u.2 + c * v.2)

/-- At n the pair consists of C_(n-1) and C_n, starting with 1/0 and 3/1. -/
noncomputable def consecutive : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((1, 0), (3, 1))
  | n + 1 =>
    let s := consecutive n
    (s.2, combine s.1 s.2 (digit (n + 1)))

def IsPiConvOrSemiconvNum (p : ℕ) : Prop :=
  ∃ n : ℕ, ∃ q : ℕ, 0 < q ∧
    ((p, q) = (consecutive n).2 ∨
      ∃ c : ℕ, 0 < c ∧ c < digit (n + 1) ∧
        (p, q) = combine (consecutive n).1 (consecutive n).2 c)

theorem main :
    ∀ k₁ k₂ : ℕ, k₁ < k₂ → IsRecordLow k₁ → IsRecordLow k₂ →
      (∀ j : ℕ, k₁ < j → j < k₂ → ¬ IsRecordLow j) →
      ∃ m p : ℕ, 0 < m ∧ IsPiConvOrSemiconvNum p ∧ k₂ - k₁ = m * p := by
  sorry

end OMA.S_oeis_a383283_c2
