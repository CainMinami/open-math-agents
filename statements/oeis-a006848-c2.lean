-- corrects: oeis-a006848
import Mathlib

namespace OMA.S_oeis_a006848_c2

def feasible (n : ℕ) (A : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i j, 0 ≤ A i j) ∧
  (∀ i, ∑ j, A i j ≤ 1)

/-! Symmetry gives the column bounds. Extremality is expressed by the
midpoint criterion for a convex set. -/
def vertex (n : ℕ) (A : Fin n → Fin n → ℝ) : Prop :=
  feasible n A ∧ ∀ B C, feasible n B → feasible n C →
    (∀ i j, B i j + C i j = 2 * A i j) → B = A

noncomputable def a (n : ℕ) := Nat.card {A // vertex n A}

noncomputable def f : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ) / n.factorial

open PowerSeries in
theorem main : IsUnit f ∧
    ((X - 1)^2 * (X + 1)^2) * derivative ℚ f =
      (2 + X + X^4 + X^5 - 2*X^3 - 2*X^2) * f := by sorry

end OMA.S_oeis_a006848_c2
