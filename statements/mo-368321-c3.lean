-- corrects: mo-368321-c2
import Mathlib

/-!
# Uniqueness of solutions to a Cauchy problem with quadratic nonlinearity

Source: https://mathoverflow.net/questions/368321

The problem asks whether, for an open bounded set `U ⊂ ℝ²` with smooth boundary
`Γ = ∂U` and `T > 0`, the classical solution `φ(t, x, y)` of
`∂_t φ = ∂_x² φ + (∂_x φ)²` in `(0, T) × U`, `∂_x ∂_y φ = 0` on `{T} × Γ`,
with distributional initial datum `lim_{t → 0⁺} φ = δ(x - y)`, is unique.

What was missing in `mo-368321-c2`:
- `mo-368321-c2` restricted solutions to `C^∞` on `(0, T) × ℝ²` (plus one-sided
  `C²` regularity in time and space at `{T} × ∂U`), instead of the defined
  classical class (`C¹` in time and `C²` in space on `(0, T) × U`), strictly
  weakening uniqueness.
- `mo-368321-c2` stated unconditional uniqueness for all `U` without resolving
  the dichotomy between domains meeting the diagonal `{x = y}` and domains
  disjoint from it.

The local defining-function characterization `SmoothBoundary` and the diagonal
distributional trace formulation follow `mo-368321-c2`.

Complete answer stated in `main`:
1. If `U` meets the diagonal `{(x, x) | x ∈ ℝ}`, then no classical (`C¹` in
   time, `C²` in space) solution exists on `(0, T) × U`.
2. If `U` is nonempty and disjoint from the diagonal, then at least two
   distinct smooth (`C^∞` on `(0, ∞) × ℝ²`) solutions exist (and if `closure U`
   is disjoint from the diagonal, they also satisfy the global distributional
   initial trace on `ℝ²`).
3. Consequently, uniqueness on `(0, T) × U` holds if and only if `U = ∅` or
   `U` meets the diagonal, and unconditional uniqueness fails.
-/

namespace OMA.S_mo_368321_c3

open Filter Set MeasureTheory
open scoped Topology ContDiff

/-- Local defining-function characterization of a smooth boundary in `ℝ²`
(following `mo-368321-c2`). -/
def SmoothBoundary (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ frontier U, ∃ (V : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ),
    IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ ∞ ρ V ∧ ρ p = 0 ∧
    (deriv (fun x => ρ (x, p.2)) p.1 ≠ 0 ∨ deriv (fun y => ρ (p.1, y)) p.2 ≠ 0) ∧
    ∀ q ∈ V, (q ∈ U ↔ ρ q < 0)

/-- Distributional convergence `lim_{t → 0⁺} φ(t, ·) = δ(x - y)` tested against
smooth compactly supported functions supported in `U`. -/
def DeltaTraceOn (U : Set (ℝ × ℝ)) (φ : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
    Tendsto (fun t => ∫ p : ℝ × ℝ, φ t p * f p) (𝓝[>] 0) (𝓝 (∫ y : ℝ, f (y, y)))

/-- Classical solution of class `C¹` in time and `C²` in space on `(0, T) × U`
for `∂_t φ = ∂_x² φ + (∂_x φ)²` in `(0, T) × U`, with final-time condition
`∂_x ∂_y φ = 0` on `{T} × ∂U` and distributional initial condition `δ(x - y)`
on `U`. -/
def IsSolution (U : Set (ℝ × ℝ)) (T : ℝ) (φ : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry φ) (Ioo 0 T ×ˢ U) ∧
  (∀ p ∈ U, ContDiffOn ℝ 1 (fun t => φ t p) (Ioo 0 T)) ∧
  ContinuousOn (fun q : ℝ × ℝ × ℝ => deriv (fun s => φ s q.2) q.1) (Ioo 0 T ×ˢ U) ∧
  (∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (φ t) U) ∧
  (∀ t ∈ Ioo 0 T, ∀ p ∈ U,
    deriv (fun s => φ s p) t =
      deriv (fun x => deriv (fun z => φ t (z, p.2)) x) p.1 +
        (deriv (fun x => φ t (x, p.2)) p.1) ^ 2) ∧
  (∀ p ∈ frontier U,
    ContinuousWithinAt (Function.uncurry φ) (Iic T ×ˢ closure U) (T, p) ∧
    ContDiffAt ℝ 2 (φ T) p ∧
    deriv (fun x => deriv (fun y => φ T (x, y)) p.2) p.1 = 0) ∧
  DeltaTraceOn U φ

/-- Complete answer to MathOverflow 368321:
- If `U` meets the diagonal, no classical solution exists.
- If `U` is nonempty and disjoint from the diagonal, two distinct `C^∞`
  solutions exist (with global `ℝ²` trace whenever `closure U` avoids the
  diagonal).
- Uniqueness holds for `(U, T)` iff `U = ∅` or `U` meets the diagonal.
- Unconditional uniqueness fails. -/
theorem main :
    (∀ (U : Set (ℝ × ℝ)) (T : ℝ), IsOpen U → Bornology.IsBounded U →
      SmoothBoundary U → 0 < T →
      (∃ x : ℝ, (x, x) ∈ U) → ¬ ∃ φ, IsSolution U T φ) ∧
    (∀ (U : Set (ℝ × ℝ)) (T : ℝ), IsOpen U → Bornology.IsBounded U →
      SmoothBoundary U → 0 < T →
      U.Nonempty → (∀ x : ℝ, (x, x) ∉ U) →
      ∃ φ ψ, IsSolution U T φ ∧ IsSolution U T ψ ∧
        ContDiffOn ℝ ∞ (Function.uncurry φ) (Ioi 0 ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (Function.uncurry ψ) (Ioi 0 ×ˢ univ) ∧
        ((∀ x : ℝ, (x, x) ∉ closure U) → DeltaTraceOn univ φ ∧ DeltaTraceOn univ ψ) ∧
        ∃ t ∈ Ioo 0 T, ∃ p ∈ U, φ t p ≠ ψ t p) ∧
    (∀ (U : Set (ℝ × ℝ)) (T : ℝ), IsOpen U → Bornology.IsBounded U →
      SmoothBoundary U → 0 < T →
      ((∀ φ ψ, IsSolution U T φ → IsSolution U T ψ →
          ∀ t ∈ Ioo 0 T, ∀ p ∈ U, φ t p = ψ t p) ↔
        (U = ∅ ∨ ∃ x : ℝ, (x, x) ∈ U))) ∧
    (¬ ∀ (U : Set (ℝ × ℝ)) (T : ℝ), IsOpen U → Bornology.IsBounded U →
      SmoothBoundary U → 0 < T →
      ∀ φ ψ, IsSolution U T φ → IsSolution U T ψ →
      ∀ t ∈ Ioo 0 T, ∀ p ∈ U, φ t p = ψ t p) := by
  sorry

end OMA.S_mo_368321_c3
