-- corrects: mo-245013
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Star.Real

/-!
# Can finitely many feasible matrices approximate all SDP objectives?

Source: https://mathoverflow.net/questions/245013
The original edition discusses a vertex assertion for linear programs. This
edition addresses the uniform approximation question for the semidefinite
program itself. The author asks in a comment about a multiplicative guarantee.

Use the trace-one PSD section (two linear inequalities), in every dimension
at least two. For any finite collection of feasible matrices, some symmetric
objective has attained maximum 1 while all sampled values are at most -M,
for any prescribed M. This precludes even a positive fraction of the optimum,
as well as uniform absolute error without an objective norm bound. A collection
may depend on the constraints and accuracy, but is chosen before the objective.
-/

namespace OMA.S_mo_245013_c2

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- One affine section of the positive semidefinite cone. -/
def feasible {n : ℕ} (X : Mat n) : Prop := X.PosSemidef ∧ X.trace = 1

/-- Frobenius pairing. -/
noncomputable def value {n : ℕ} (C X : Mat n) : ℝ :=
  ∑ i, ∑ j, C i j * X i j

theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ (V : Finset (Mat n)), (∀ X ∈ V, feasible X) →
      ∀ M : ℝ, ∃ C : Mat n, C.IsSymm ∧
        IsGreatest (value C '' {X | feasible X}) 1 ∧
        ∀ X ∈ V, value C X ≤ -M := by
  sorry

end OMA.S_mo_245013_c2
