-- corrects: mo-302691-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/302691

Obstruction to the existence of a complex-valued determinant function on a
type II₁ von Neumann algebra.

In `mo-302691-c2`, the statement ruled out only continuous multiplicative maps
satisfying the complex exponential law `D (exp x) = exp (τ x)` and taking a
value outside `ℝ≥0`. Because the exponential law `D (exp x) = exp (τ x)` is
already unsatisfiable on any type II₁ algebra with a nonzero finite trace, that
negated existential held vacuously without using continuity or `ℝ≥0`, and it
left unanswered what happens for general multiplicative maps `Aˣ →* ℂ` as well
as what structural obstruction prevents a genuine complex-valued determinant.

Here we formalize the complete answer for any type II₁ von Neumann algebra `M`
acting on a complex Hilbert space `H` with a nonzero continuous positive finite
trace `τ`:

1. The Fuglede–Kadison determinant
   `fugledeKadisonDet τ u = Real.exp ((1 / 2) * (τ (CFC.log (star u * u))).re)`
   is continuous and multiplicative on `Mˣ`, and composing it with a complex
   character of `ℝ>0` yields a continuous nontrivial multiplicative map
   `D : Mˣ →* ℂ` whose image intersects `ℂ \ ℝ≥0`.
2. Structurally, every unitary in `M` lies in the norm closure of the
   commutator subgroup `commutator Mˣ`. Consequently, every continuous
   multiplicative map `D : Mˣ →* ℂ` is identically `1` on all unitaries, and
   therefore every continuous multiplicative map that takes values in `ℝ≥0` on
   positive invertible operators must take values in `ℝ≥0` on all of `Mˣ` (a
   non-vacuous rigidity property satisfied by `fugledeKadisonDet τ`).
3. Every multiplicative map `D : Mˣ →* ℂ` that is complex-differentiable on
   `Mˣ` is identically `1`.
4. No multiplicative map `D : Mˣ →* ℂ` (continuous or not) satisfies the
   complex exponential law `D (exp x) = exp (τ x)` (the core projection-halving
   obstruction from `mo-302691-c2`, stated without vacuous extra hypotheses).
-/

namespace OMA.S_mo_302691_c3

universe u

open scoped ComplexOrder NNReal

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance (M : VonNeumannAlgebra H) :
    IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  rw [M.coe_toStarSubalgebra, ← M.centralizer_centralizer]
  exact Set.isClosed_centralizer _

/-- Finiteness and the projection-halving characterization of type II₁
(adapted from `mo-302691-c2` to concrete von Neumann algebras): every isometry
is unitary and every projection splits into two orthogonal Murray–von Neumann
equivalent projections. -/
def TypeII₁ (M : VonNeumannAlgebra H) : Prop :=
  (∀ v : M.toStarSubalgebra, star v * v = 1 → v * star v = 1) ∧
  ∀ p : M.toStarSubalgebra, IsStarProjection p → ∃ q r v : M.toStarSubalgebra,
    IsStarProjection q ∧ IsStarProjection r ∧ q * r = 0 ∧
    q + r = p ∧ star v * v = q ∧ v * star v = r

/-- The Fuglede–Kadison determinant on invertible elements of `M` induced by a
continuous trace `τ`, given by `Δ_τ(u) = exp((1 / 2) * Re(τ(log(u^* u))))`. -/
noncomputable def fugledeKadisonDet {M : VonNeumannAlgebra H}
    (τ : M.toStarSubalgebra →L[ℂ] ℂ) (u : M.toStarSubalgebraˣ) : ℝ :=
  Real.exp ((1 / 2 : ℝ) *
    (τ (CFC.log (star (u : M.toStarSubalgebra) * (u : M.toStarSubalgebra)))).re)

/-- Complete resolution of MathOverflow 302691 for any type II₁ von Neumann
algebra `M` with a nonzero continuous positive finite trace `τ`. -/
theorem main :
    ∀ (M : VonNeumannAlgebra H), TypeII₁ M →
    ∀ τ : M.toStarSubalgebra →L[ℂ] ℂ,
    (∀ a b, τ (a * b) = τ (b * a)) →
    (∀ a, 0 ≤ τ (star a * a)) →
    τ 1 ≠ 0 →
    (Continuous (fugledeKadisonDet τ) ∧
      (∀ a b : M.toStarSubalgebraˣ,
        fugledeKadisonDet τ (a * b) = fugledeKadisonDet τ a * fugledeKadisonDet τ b) ∧
      (∃ D : M.toStarSubalgebraˣ →* ℂ, Continuous D ∧
        ∃ u : M.toStarSubalgebraˣ, D u ∉ Set.range (fun t : ℝ≥0 => (t : ℂ)))) ∧
    ((∀ u : M.toStarSubalgebraˣ, star (u : M.toStarSubalgebra) * (u : M.toStarSubalgebra) = 1 →
        ∀ ε : ℝ, 0 < ε → ∃ c ∈ commutator M.toStarSubalgebraˣ,
          ‖(u : M.toStarSubalgebra) - (c : M.toStarSubalgebra)‖ < ε) ∧
      (∀ D : M.toStarSubalgebraˣ →* ℂ, Continuous D →
        ∀ u : M.toStarSubalgebraˣ, star (u : M.toStarSubalgebra) * (u : M.toStarSubalgebra) = 1 →
          D u = 1) ∧
      (∀ D : M.toStarSubalgebraˣ →* ℂ, Continuous D →
        (∀ h : M.toStarSubalgebraˣ, 0 ≤ (h : M.toStarSubalgebra) →
          D h ∈ Set.range (fun t : ℝ≥0 => (t : ℂ))) →
        ∀ a : M.toStarSubalgebraˣ, D a ∈ Set.range (fun t : ℝ≥0 => (t : ℂ)))) ∧
    (∀ (D : M.toStarSubalgebraˣ →* ℂ) (f : M.toStarSubalgebra → ℂ),
      (∀ u : M.toStarSubalgebraˣ, f (u : M.toStarSubalgebra) = D u) →
      (∀ u : M.toStarSubalgebraˣ, DifferentiableAt ℂ f (u : M.toStarSubalgebra)) →
      ∀ u : M.toStarSubalgebraˣ, D u = 1) ∧
    (¬ ∃ D : M.toStarSubalgebraˣ →* ℂ,
      ∀ (x : M.toStarSubalgebra) (u : M.toStarSubalgebraˣ),
        (u : M.toStarSubalgebra) = NormedSpace.exp x → D u = Complex.exp (τ x)) := by
  sorry

end OMA.S_mo_302691_c3
