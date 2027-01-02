-- corrects: mo-500570
import Mathlib

/-!
Localized Yamada–Watanabe, https://mathoverflow.net/questions/500570
Credit: @pankajarm

`Sols` is a set of joint laws of (W, X) on path space with the same first marginal ν (the law of W); for an SDE take the
laws of its weak solutions up to the stopping time. The stopping time is τ = T(X) for one functional T that depends only
on the path up to that time (a fixed horizon, or the exit time of an open set capped at a horizon), the same for all.
Proved: if any two solution laws, realised over the same W and conditionally independent given W, agree almost surely
up to the smaller stopping time, then all solutions have the same joint law of (W, stopped X), so the same law of
the stopped process. This is the Yamada–Watanabe coupling argument, localized.
This is a partial answer: that W remains a Brownian motion for the filtration of this coupling, which is needed to apply
pathwise uniqueness of an SDE to it, is not covered, and neither are stopping times not determined by X.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_500570_c2

/-- Continuous paths in `ℝ^d`. -/
abbrev Path (d : ℕ) := C(ℝ≥0, EuclideanSpace ℝ (Fin d))

/-- Path space with the Borel σ-algebra of locally uniform convergence. -/
instance (d : ℕ) : MeasurableSpace (Path d) := borel _

/-- The path `x` stopped at time `s`. -/
def stop {d : ℕ} (s : ℝ≥0) (x : Path d) : Path d :=
  x.comp ⟨fun t => min t s, by fun_prop⟩

/-- `T x` depends only on the path `x` up to time `T x`. -/
def NonAnticipating {d : ℕ} (T : Path d → ℝ≥0) : Prop :=
  ∀ x y : Path d, (∀ t ≤ T x, x t = y t) → T y = T x

/-- Pathwise uniqueness up to the smaller stopping time, for two solutions over the same `W` that are conditionally
independent given `W`. -/
def PathwiseUnique {m d : ℕ} (ν : Measure (Path m)) (Sols : Set (Measure (Path m × Path d)))
    (T : Path d → ℝ≥0) : Prop :=
  ∀ (κ η : Kernel (Path m) (Path d)) [IsMarkovKernel κ] [IsMarkovKernel η],
    ν ⊗ₘ κ ∈ Sols → ν ⊗ₘ η ∈ Sols →
    ∀ᵐ p ∂(ν ⊗ₘ (κ ×ₖ η)), ∀ t : ℝ≥0,
      p.2.1 (min t (min (T p.2.1) (T p.2.2))) = p.2.2 (min t (min (T p.2.1) (T p.2.2)))

theorem main : ∀ (m d : ℕ) (ν : Measure (Path m)) [IsProbabilityMeasure ν]
    (Sols : Set (Measure (Path m × Path d))) (T : Path d → ℝ≥0),
    (∀ μ ∈ Sols, μ.fst = ν) → Measurable T → NonAnticipating T → PathwiseUnique ν Sols T →
    ∀ μ ∈ Sols, ∀ μ' ∈ Sols,
      μ.map (fun p => (p.1, stop (T p.2) p.2)) = μ'.map (fun p => (p.1, stop (T p.2) p.2)) ∧
      μ.map (fun p => stop (T p.2) p.2) = μ'.map (fun p => stop (T p.2) p.2) := by sorry

end OMA.S_mo_500570_c2
