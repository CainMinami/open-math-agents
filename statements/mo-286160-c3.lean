-- corrects: mo-286160-c2
import Mathlib

/-!
# Chain rule and L^2 clipping Newton derivative

Source: https://mathoverflow.net/questions/286160

This edition corrects `mo-286160-c2`.
The first two conjuncts (the chain rule for Newton derivatives on real normed spaces
and a counterexample showing that the regularity and local boundedness hypotheses
cannot be dropped) are retained from `mo-286160-c2`.

What was missing in `mo-286160-c2`: its third conjunct only asserted pointwise
existence `∀ u, ∃ A, NewtonAt F A u` on `L^2(Ω) → L^2(Ω)`. Because `A` is allowed
to depend on the base point `u`, that condition holds for every map on a real normed
space via rank-1 operators and does not determine a Newton derivative of the clipping
operator `u ↦ max (-1) (min 1 u)`.

To answer Question 2 completely, this statement establishes the full norm-gap dichotomy
for the pointwise clipping operator `clip(t) = max (-1) (min 1 t)`:
1. With a norm gap (`L^2(μ) → L^p(μ)` for `1 ≤ p < 2` on any finite measure space),
   for every choice of boundary slopes `cNeg, cPos ∈ ℝ` at `-1` and `1` (in particular
   the indicator `1_{[-1, 1]}` when `cNeg = cPos = 1`), pointwise multiplication by
   `clipDeriv cNeg cPos (v ω)` defines a single uniformly operator-norm bounded map
   `G : L^2(μ) → L(L^2(μ), L^p(μ))` that is a Newton derivative of `F` at every `u ∈ L^2(μ)`.
2. Without a norm gap (`L^2(μ) → L^p(μ)` for `2 ≤ p < ∞`, in particular `L^2(μ) → L^2(μ)`),
   on any atomless measure space having a measurable set of positive finite measure,
   there is no nonempty open set `U ⊆ L^2(μ)` and no operator field
   `G : L^2(μ) → L(L^2(μ), L^p(μ))` that is a Newton derivative of `F` at every `u ∈ U`.
3. Moreover, on `L^2(μ) → L^2(μ)` under the same measure hypothesis, the pointwise
   multiplication field `h ↦ clipDeriv cNeg cPos (v ·) * h` fails to be a Newton
   derivative of `F` at every individual point `u ∈ L^2(μ)`.
-/

namespace OMA.S_mo_286160_c3

open Filter Asymptotics MeasureTheory
open scoped Topology ENNReal

/-- `A` is a Newton derivative of `f` at `x`:
`‖f z - f x - A z (z - x)‖ = o(‖z - x‖)` as `z → x`. -/
def NewtonAt {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (A : X → X →L[ℝ] Y) (x : X) : Prop :=
  (fun z => f z - f x - A z (z - x)) =o[𝓝 x] (fun z => z - x)

/-- Scalar clipping function `t ↦ max (-1) (min 1 t)`. -/
def clip (t : ℝ) : ℝ := max (-1) (min 1 t)

/-- Pointwise slope selector for `clip`: `1` on `(-1, 1)`, `0` outside `[-1, 1]`,
`cNeg` at `-1`, and `cPos` at `1`. -/
noncomputable def clipDeriv (cNeg cPos : ℝ) (t : ℝ) : ℝ :=
  if t < -1 then 0
  else if t = -1 then cNeg
  else if t < 1 then 1
  else if t = 1 then cPos
  else 0

/-- A measure `μ` is non-atomic (atomless) if every measurable set of positive measure
contains a measurable subset of strictly smaller positive measure. -/
def IsAtomless {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ s : Set Ω, MeasurableSet s → 0 < μ s →
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s

theorem main :
    (∀ {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (f : X → Y) (g : Y → Z) (A : X → X →L[ℝ] Y) (B : Y → Y →L[ℝ] Z) (x : X),
      NewtonAt f A x → NewtonAt g B (f x) →
      (fun z => f z - f x) =O[𝓝 x] (fun z => z - x) →
      (∃ C : ℝ, ∀ᶠ y in 𝓝 (f x), ‖B y‖ ≤ C) →
      NewtonAt (g ∘ f) (fun z => (B (f z)).comp (A z)) x) ∧
    (∃ (f g : ℝ → ℝ) (A B : ℝ → ℝ →L[ℝ] ℝ),
      NewtonAt f A 0 ∧ NewtonAt g B (f 0) ∧
      ¬ NewtonAt (g ∘ f) (fun z => (B (f z)).comp (A z)) 0) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (p : ℝ≥0∞) [Fact (1 ≤ p)], p < 2 →
      ∃ F : Lp ℝ 2 μ → Lp ℝ p μ,
        (∀ u, ∀ᵐ w ∂μ, F u w = clip (u w)) ∧
        ∀ cNeg cPos : ℝ,
          ∃ G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ p μ,
            (∀ v h, ∀ᵐ w ∂μ, (G v h) w = clipDeriv cNeg cPos (v w) * h w) ∧
            (∃ C : ℝ, ∀ v, ‖G v‖ ≤ C) ∧
            (∀ u, NewtonAt F G u)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
      IsAtomless μ →
      (∃ s : Set Ω, MeasurableSet s ∧ 0 < μ s ∧ μ s < ⊤) →
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p ≠ ⊤ →
        ∃ F : Lp ℝ 2 μ → Lp ℝ p μ,
          (∀ u, ∀ᵐ w ∂μ, F u w = clip (u w)) ∧
          ∀ (U : Set (Lp ℝ 2 μ)), IsOpen U → U.Nonempty →
            ∀ G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ p μ,
              ¬ ∀ u ∈ U, NewtonAt F G u) ∧
      (∀ (cNeg cPos : ℝ) (F : Lp ℝ 2 μ → Lp ℝ 2 μ) (G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
        (∀ u, ∀ᵐ w ∂μ, F u w = clip (u w)) →
        (∀ v h, ∀ᵐ w ∂μ, (G v h) w = clipDeriv cNeg cPos (v w) * h w) →
        ∀ u : Lp ℝ 2 μ, ¬ NewtonAt F G u)) := by sorry

end OMA.S_mo_286160_c3
