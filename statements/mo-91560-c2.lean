-- corrects: mo-91560
import Mathlib

/-!
MathOverflow 91560. Use super-logarithmic confinement and take the
orthonormal system and its three-term recurrence as given. The constants
are uniform over the systems, including choices of polynomial signs.
-/
namespace OMA.S_mo_91560_c2
open Filter MeasureTheory Polynomial

def System (V : ℝ → ℝ) (N : ℕ) (P : ℕ → ℝ[X]) (a b : ℕ → ℝ) : Prop :=
  (∀ i, (P i).natDegree = i) ∧
  (∀ i j, Integrable (fun x => (P i).eval x * (P j).eval x * Real.exp (-(N : ℝ) * V x)) ∧
    (∫ x, (P i).eval x * (P j).eval x * Real.exp (-(N : ℝ) * V x)) =
      if i = j then 1 else 0) ∧
  ∀ k, X * P k = C (a (k + 1)) * P (k + 1) + C (b k) * P k + C (a k) * P (k - 1)

theorem main :
    ∀ V : ℝ → ℝ, Continuous V →
      Tendsto (fun x => V x / Real.log |x|) (comap abs atTop) atTop →
      ∃ ε M : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
        ∀ (P : ℕ → ℝ[X]) (a b : ℕ → ℝ), System V N P a b →
          ∀ k : ℕ, |(k : ℝ) / N - 1| ≤ ε → |a k| ≤ M ∧ |b k| ≤ M := by
  sorry

end OMA.S_mo_91560_c2
