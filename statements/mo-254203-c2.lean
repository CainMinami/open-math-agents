-- corrects: mo-254203
import Mathlib

/-!
# Error estimate on convolution of mollifiers

Source: https://mathoverflow.net/questions/254203

Given an open set `ω ⊆ ℝ^d`, a compact subset `K ⊆ ω`, an exponent `1 ≤ p ≤ ∞`, a Sobolev
function `u ∈ W^{1,p}(ω)` with weak gradient `g = ∇u`, and a nonnegative smooth mollifier
`ρ ∈ C_c^∞(ℝ^d)` supported in the closed unit ball `B̄_1(0)` with `∫_{B_1(0)} ρ = 1`, define
the mollification
  `u_ε(x) = ∫_{y ∈ ω} u(y) ε^{-d} ρ((x - y) / ε) dy`
(which equals `∫_{ℝ^d} (ω.indicator u)(x - y) ε^{-d} ρ(y / ε) dy` by substitution `y ↦ x - y`,
and equals `∫_{B_ε(0)} u(x - y) ε^{-d} ρ(y / ε) dy` for `x ∈ K` and `0 < ε < dist(K, ωᶜ)`).
The theorem states that there is a universal constant `C > 0` such that for every `d`, open
`ω ⊆ ℝ^d`, and compact `K ⊆ ω`, there exists `δ > 0` such that for all `1 ≤ p ≤ ∞`, all
mollifiers `ρ`, all `u ∈ W^{1,p}(ω)` with weak gradient `g`, and all `0 < ε < δ`,
  `‖u - u_ε‖_{L^p(K)} ≤ C * ε * ‖g‖_{L^p(ω)}`.

How `mo-254203-c2` fixes `mo-254203`:
The MathOverflow post misprinted `ρ(x / ε)` in place of `ρ(y / ε)` and mixed the integration
domain `ω` with the shifted argument `u(x - y)`. The previous edition `mo-254203` formalized a
1D counterexample (`p = ∞`, `u = 1`, `K = [1, 2]`, `ω = (0, 3)`) refuting the misprinted
formula. This corrected edition restores the intended standard mollifier convolution and states
the full `W^{1,p}(ω)` error estimate in arbitrary dimension `d` for all `1 ≤ p ≤ ∞`.
-/

open MeasureTheory
open scoped ContDiff ENNReal

namespace OMA.S_mo_254203_c2

/-- A nonnegative smooth mollifier on `ℝ^d` supported in the closed unit ball with unit
integral over the open unit ball `B_1(0)`. -/
def IsMollifier {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧
  HasCompactSupport ρ ∧
  tsupport ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
  (∀ x, 0 ≤ ρ x) ∧
  (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ρ x) = 1

/-- Standard mollification `u_ε(x) = ∫_{y ∈ Ω} u(y) ε^{-d} ρ((x - y) / ε) dy` of a function
`u` on `Ω ⊆ ℝ^d`. -/
noncomputable def mollification {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u ρ : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y in Ω, u y * (ε ^ d)⁻¹ * ρ (ε⁻¹ • (x - y))

/-- Weak gradient relation on an open set `Ω ⊆ ℝ^d`: for every coordinate `i : Fin d` and
every test function `φ ∈ C_c^∞(Ω)`,
`∫_Ω u (∂_i φ) = - ∫_Ω g_i φ`. -/
def HasWeakGrad {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      -(∫ x in Ω, g x i * φ x)

/-- Membership `u ∈ W^{1,p}(Ω)` witnessed by a weak gradient `g ∈ L^p(Ω; ℝ^d)`. -/
def InW1p {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemLp u p (volume.restrict Ω) ∧
  MemLp g p (volume.restrict Ω) ∧
  HasWeakGrad Ω u g

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin d))),
        IsOpen Ω → IsCompact K → K ⊆ Ω →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (p : ℝ≥0∞), 1 ≤ p →
          ∀ (ρ : EuclideanSpace ℝ (Fin d) → ℝ), IsMollifier ρ →
          ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
            (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
            InW1p Ω p u g →
            ∀ ε : ℝ, 0 < ε → ε < δ →
              eLpNorm (fun x => u x - mollification Ω u ρ ε x) p (volume.restrict K) ≤
                ENNReal.ofReal (C * ε) * eLpNorm g p (volume.restrict Ω) := by
  sorry

end OMA.S_mo_254203_c2
