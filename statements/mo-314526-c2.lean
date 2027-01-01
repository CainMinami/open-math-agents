-- corrects: mo-314526
import Mathlib

/-!
# Square-root fluctuations under two- and four-point correlation conditions

MathOverflow 314526. Work with the law of the entire two-sided process.
At a fixed origin require zero covariance at nonzero lags and an upper
bound on centered four-point correlations by the three pairings.
For instance, four-wise independent coordinates of positive variance
and finite fourth moment satisfy these conditions. No mixing rate or
Gaussian limit is required. The two probability bounds express tightness
and uniform separation from the point mass at zero.
-/

namespace OMA.S_mo_314526_c2

open MeasureTheory

def shift (x : ℤ → ℝ) (i : ℤ) : ℝ := x (i + 1)

noncomputable def centered (P : Measure (ℤ → ℝ)) (i : ℤ) (x : ℤ → ℝ) : ℝ :=
  x i - ∫ y, y 1 ∂P

noncomputable def fluct (P : Measure (ℤ → ℝ)) (n : ℕ) (x : ℤ → ℝ) : ℝ :=
  (∑ i : Fin n, centered P ((i.val : ℤ) + 1) x) / Real.sqrt n

theorem main : ∀ (P : Measure (ℤ → ℝ)) [IsProbabilityMeasure P],
    Ergodic shift P → Integrable (fun x => x 1) P →
    ∀ v K : ℝ, 0 < v → 0 < K →
    (∀ j : ℤ, Integrable (fun x => centered P 1 x * centered P j x) P ∧
      (∫ x, centered P 1 x * centered P j x ∂P) = if j = 1 then v else 0) →
    (∀ j k l : ℤ,
      Integrable (fun x => centered P 1 x * centered P j x *
        centered P k x * centered P l x) P ∧
      (∫ x, centered P 1 x * centered P j x * centered P k x * centered P l x ∂P) ≤
        (if l = k ∧ j = 1 then K else 0) +
        (if l = j ∧ k = 1 then K else 0) +
        (if l = 1 ∧ k = j then K else 0)) →
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ n : ℕ, 0 < n → P.real {x | R ≤ |fluct P n x|} ≤ ε) ∧
    (∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
      ∀ n : ℕ, 0 < n → δ ≤ P.real {x | r ≤ |fluct P n x|}) := by sorry

end OMA.S_mo_314526_c2
