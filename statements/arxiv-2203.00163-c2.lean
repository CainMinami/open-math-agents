-- corrects: arxiv-2203.00163
import Mathlib

/-!
Symmetry and Asymmetry in the 1+N Coorbital Problem (Y. Deng, M. Hampton, Z. Wang),
https://arxiv.org/abs/2203.00163

Question (abstract, after the cases N = 4, 6, 8): "there exist symmetric relative equilibria with
asymmetric positive masses. This result can be generalized to other homogeneous potentials, and we
conjecture similar results hold for larger even numbers of infinitesimal masses."

Full answer: for every even N >= 4 and every exponent s >= 2 (s = 3 Newtonian, s = 2 vortices) there are
N distinct points on the circle, symmetric under reflection in the axis of angle 0, and positive masses in
relative equilibrium, such that the identity is the only symmetry of the configuration that preserves the masses.
Here a symmetry is any permutation of the points induced by a rotation or reflection of the circle. So the
masses are not invariant under the reflection, nor under any other symmetry the configuration may have; this
rules out the regular polygon with alternating masses, which satisfied the parent statement.

Model: angles `θ i` increasing in (-π, π), `θ i.rev = -θ i`, and the coorbital equations F m = 0 with
f(t) = sin t (1/r^s - 1), r = sqrt(2 - 2 cos t) (the diagonal term vanishes since sin 0 = 0).
Exponents s < 2 are not treated. We did not check whether this case is in the literature.
Idea: minimise Hall's potential over symmetric configurations for prescribed symmetric masses, then use that an
antisymmetric matrix anticommuting with the reflection has equally many symmetric and antisymmetric kernel vectors.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2203_00163_c2

/-- The coorbital interaction f(t) = sin t (1/r^s - 1), with r the distance of two points at angle t. -/
noncomputable def interaction (s t : ℝ) : ℝ :=
  Real.sin t * (1 / Real.sqrt (2 - 2 * Real.cos t) ^ s - 1)

/-- The relative equilibrium equations F m = 0. -/
def IsRelativeEquilibrium {N : ℕ} (s : ℝ) (θ m : Fin N → ℝ) : Prop :=
  ∀ i, ∑ j, interaction s (θ i - θ j) * m j = 0

/-- `σ` is induced by a rotation or a reflection of the circle carrying the points to themselves. -/
def IsSymmetry {N : ℕ} (θ : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : Prop :=
  ∃ c : ℝ, (∀ i, ∃ k : ℤ, θ (σ i) = c + θ i + k * (2 * Real.pi)) ∨
    (∀ i, ∃ k : ℤ, θ (σ i) = c - θ i + k * (2 * Real.pi))

theorem main : ∀ (N : ℕ), 4 ≤ N → Even N → ∀ (s : ℝ), 2 ≤ s →
    ∃ (θ m : Fin N → ℝ),
      StrictMono θ ∧ (∀ i, θ i ∈ Set.Ioo (-Real.pi) Real.pi) ∧
      (∀ i, θ i.rev = -θ i) ∧ (∀ i, 0 < m i) ∧
      IsRelativeEquilibrium s θ m ∧
      ∀ σ : Equiv.Perm (Fin N), IsSymmetry θ σ → (∀ i, m (σ i) = m i) → σ = 1 := by
  sorry

end OMA.S_arxiv_2203_00163_c2
