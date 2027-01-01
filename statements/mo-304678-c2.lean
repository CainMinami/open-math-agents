-- corrects: mo-304678
import Mathlib

/-!
MathOverflow 304678. For a one-dimensional inducing character, the weakly
good range uses the full ρ, and the weakly fair range uses ρ(𝔲).

Work in the real Euclidean root space with x = Re λ. A compatible positive
system P is selected by a regular height, and the parabolic grading d is
nonnegative on P. Its zero roots in P are the positive Levi roots, and
its strictly positive roots form Δ(𝔲). We spell out reflection closure
of P ∪ (-P) on positive representatives. Neither crystallographic
integrality nor a restriction on the real form is needed, so this includes
every θ-stable parabolic and allows arbitrary real central parameters.
-/
namespace OMA.S_mo_304678_c2
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def rootReflection (b a : V) : V :=
  a - (2 * ⟪a, b⟫ / ⟪b, b⟫) • b

noncomputable def nilRoots (P : Finset V) (d : V →ₗ[ℝ] ℝ) : Finset V :=
  P.filter fun a => 0 < d a

noncomputable def rho (S : Finset V) : V := (2 : ℝ)⁻¹ • ∑ a ∈ S, a

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (P : Finset E) (height d : E →ₗ[ℝ] ℝ) (x : E),
      (∀ b ∈ P, 0 < height b) →
      (∀ b ∈ P, ∀ a ∈ P, rootReflection b a ∈ P ∨ -rootReflection b a ∈ P) →
      (∀ a ∈ P, 0 ≤ d a) →
      (∀ b ∈ P, d b = 0 → ⟪x, b⟫ = 0) →
      (∀ a ∈ nilRoots P d, 0 ≤ ⟪x + rho P, a⟫) →
      ∀ a ∈ nilRoots P d, 0 ≤ ⟪x + rho (nilRoots P d), a⟫ := by sorry

end OMA.S_mo_304678_c2
