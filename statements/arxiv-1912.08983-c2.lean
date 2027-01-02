-- corrects: arxiv-1912.08983
import Mathlib

/-!
# Uniqueness of radial solutions of the one-dimensional weighted q-Laplace equation

Source: https://arxiv.org/abs/1912.08983
Credit: @pankajarm; the reduction of radial solutions to `-κ Δ_q^d v = f` on `(0, R)` is by Jarkko Siltakoski.

Background result (the radial case, the source's corollary). The equation `-κ Δ_q^d v = f` is taken in its
integrated flux form with zero flux at the origin:
`r^(d-1) |v'(r)|^(q-2) v'(r) = -(1/κ) ∫₀ʳ s^(d-1) f(s) ds` on `(0, R)`.
Two functions continuous on `(0, R]`, differentiable on `(0, R)`, solving it with the same value at `R` agree on
`(0, R]`; the proof uses that `x ↦ |x|^(q-2) x` is injective for `q > 1`. The reduction from viscosity solutions
and full uniqueness of non-radial viscosity solutions of the normalized p-Laplace equation are not covered.
-/

namespace OMA.S_arxiv_1912_08983_c2

/-- The radial equation in integrated form with zero flux at `0`. -/
def SolvesFlux (κ q d R : ℝ) (f v : ℝ → ℝ) : Prop :=
  ∀ r ∈ Set.Ioo 0 R, r ^ (d - 1) * (|deriv v r| ^ (q - 2) * deriv v r) =
    -(1 / κ) * ∫ s in (0 : ℝ)..r, s ^ (d - 1) * f s

theorem main : ∀ (κ q d R : ℝ) (f v₁ v₂ : ℝ → ℝ), 0 < κ → 1 < q → 0 < R →
    ContinuousOn v₁ (Set.Ioc 0 R) → ContinuousOn v₂ (Set.Ioc 0 R) →
    (∀ r ∈ Set.Ioo 0 R, DifferentiableAt ℝ v₁ r) → (∀ r ∈ Set.Ioo 0 R, DifferentiableAt ℝ v₂ r) →
    SolvesFlux κ q d R f v₁ → SolvesFlux κ q d R f v₂ → v₁ R = v₂ R →
    Set.EqOn v₁ v₂ (Set.Ioc 0 R) := by sorry

end OMA.S_arxiv_1912_08983_c2
