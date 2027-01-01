-- corrects: mo-272374
import Mathlib

/-!
The compact Lie group question for lines, following the rank criterion proposed
in the comments at https://mathoverflow.net/questions/272374.

Use tangent coordinates in the identity chart. The exponential is specified by
its one-parameter subgroups and their initial velocities. We take the structural
input of maximal torus theory explicitly: each tangent vector belongs to the
Lie algebra of a torus of the same positive dimension r, in a period basis.
No commutativity or countability of the period set is imposed on the whole group.
Generic lines are sampled by Baire-generic generating vectors. The property is
invariant under nonzero rescaling, and the zero vector never satisfies it.
-/
namespace OMA.S_mo_272374_c2
open scoped Manifold ContDiff

def TorusCover {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
    (exp : E → G) (r : ℕ) : Prop :=
  ∀ v : E, ∃ L : (Fin r → ℝ) →L[ℝ] E, Function.Injective L ∧ v ∈ Set.range L ∧
    (∀ x y, exp (L (x + y)) = exp (L x) * exp (L y)) ∧
    ∀ x, exp (L x) = 1 ↔ ∃ z : Fin r → ℤ, x = fun i => (z i : ℝ)

def Good {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (exp : E → G) (v : E) : Prop :=
  Function.Injective (fun t : ℝ => exp (t • v))

theorem main :
    ∀ (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
      [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
      1 < Module.finrank ℝ E →
      ∀ (exp : E → G), Continuous exp → exp 0 = 1 →
      (∀ v (s t : ℝ), exp ((s + t) • v) = exp (s • v) * exp (t • v)) →
      (∀ v, HasDerivAt (fun t : ℝ => chartAt E (1 : G) (exp (t • v))) v 0) →
      ∀ r : ℕ, 0 < r → TorusCover exp r →
      ((∀ᶠ v in residual E, Good exp v) ↔ ∃ v, Good exp v) ∧
      ((∃ v, Good exp v) ↔ 1 < r) := by sorry

end OMA.S_mo_272374_c2
