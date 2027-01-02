-- corrects: oeis-a068780
import Mathlib

/-!
# A068780

Composite numbers `n` for which `n+1` is also composite.
-/

namespace OMA.S_oeis_a068780_c2

/-- A natural number greater than one that is not prime. -/
def IsComposite (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime

/-- The defining predicate of A068780. -/
def InSeq (n : ℕ) : Prop :=
  IsComposite n ∧ IsComposite (n + 1)

/-- The number of terms of A068780 not exceeding `N`. -/
noncomputable def countUpTo (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter InSeq).card

/-! OEIS A068780 的次项系数猜测。保留末位一个单位的误差，
以涵盖原文十位小数的截断或舍入。 -/
theorem main :
    ∃ c : ℝ, |c + 0.6796763684| ≤ 0.0000000001 ∧
      Filter.Tendsto (fun n : ℕ =>
        ((countUpTo n : ℝ) - ((n : ℝ) - 2 * (n : ℝ) / Real.log n)) *
          Real.log n ^ 2 / n) Filter.atTop (nhds c) := by sorry

end OMA.S_oeis_a068780_c2
