-- corrects: mo-334719
import Mathlib

/-!
# Representation of the space of lattices in ℝⁿ
https://mathoverflow.net/questions/334719

For the first question, use one shifted Epstein series of weight n + 1,
sampled at all rational vectors. Each full lattice gives a point of
ℝ^ℚⁿ in fixed ambient coordinates. The sum omits the term at the shift
itself by the convention that the inverse of zero is zero.

The reconstruction formula detects lattice points by local unboundedness
of the samples. This gives a countable separating family, with no claim
of minimality or of a finite list like the two classical planar series.
-/

namespace OMA.S_mo_334719_c2

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def shift {n : ℕ} (q : Fin n → ℚ) : Space n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => (q i : ℝ))

noncomputable def coordinates {n : ℕ} (L : Submodule ℤ (Space n)) (q : Fin n → ℚ) : ℝ :=
  ∑' v : L, ‖(v : Space n) - shift q‖⁻¹ ^ (n + 1)

theorem main : ∀ (n : ℕ) [NeZero n] (L : Submodule ℤ (Space n))
    [DiscreteTopology L] [IsZLattice ℝ L],
    (∀ y : Space n, Summable (fun v : L => ‖(v : Space n) - y‖⁻¹ ^ (n + 1))) ∧
    (∀ x : Space n, x ∈ L ↔ ∀ ε : ℝ, 0 < ε → ∀ B : ℝ,
      ∃ q : Fin n → ℚ, dist x (shift q) < ε ∧ B < coordinates L q) ∧
    (∀ (M : Submodule ℤ (Space n)) [DiscreteTopology M] [IsZLattice ℝ M],
      coordinates L = coordinates M ↔ L = M) := by
  sorry

end OMA.S_mo_334719_c2
