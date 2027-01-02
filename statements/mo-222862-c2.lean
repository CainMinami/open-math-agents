-- corrects: mo-222862
import Mathlib

namespace OMA.S_mo_222862_c2
open MeasureTheory Set Filter
open scoped Topology

inductive StepPath (X : ℝ → ℝ) : ℝ → ℝ → Prop
  | refl (a : ℝ) : StepPath X a a
  | cons {a s b : ℝ} (lt : a < s) (le : s ≤ b)
      (flat : ∀ t ∈ Ico a s, X t = X a) (tail : StepPath X s b) : StepPath X a b

noncomputable def orientation (m : ℝ) : ℝ := if 0 ≤ m then 1 else -1

/-- The signed Stieltjes increment of the base raised to a fixed exponent. -/
noncomputable def inc (D : ℝ → StieltjesFunction ℝ) (m a b : ℝ) : ℝ :=
  orientation m * ((D m).measure (Ioc a b)).toReal

/-!
MathOverflow 222862. We use the piecewise constant interpretation of jump
processes, with finitely many jumps on each compact interval. The partition
in StepPath can depend on the outcome and may contain redundant cuts.
The result is uniform in the law, including non-Markov and non-Lévy laws.

The integrated change of variables starts with the initial exponent.
At each actual jump, add the change at the new base value and switch the
Stieltjes measure on the remaining interval. This includes singular continuous
base motion. The separate left-limit identity gives the full atom even at
simultaneous jumps. Ordinary differentiation gives only the a.e. density.
-/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (M : ℝ → Ω → ℝ) (f : ℝ → ℝ),
    (∀ t, Measurable (M t)) →
    (∀ᵐ ω ∂P, ∀ a b : ℝ, 0 ≤ a → a ≤ b → StepPath (fun t => M t ω) a b) →
    (∀ t, 0 < f t) → Monotone f → BddAbove (range f) →
    (∀ t, ContinuousWithinAt f (Ici t) t) →
    let G := fun t ω => f t ^ M t ω
    (∀ t, Measurable (G t)) ∧
    ∃ D : ℝ → StieltjesFunction ℝ, (∀ m t, D m t = orientation m * f t ^ m) ∧
      ∀ᵐ ω ∂P,
        let X := fun t => M t ω
        let g := fun t => G t ω
        ∀ a b : ℝ, 0 ≤ a → a ≤ b →
          (∀ t ∈ Ioc a b, g t - Function.leftLim g t =
            f t ^ X t - Function.leftLim f t ^ Function.leftLim X t) ∧
          (∀ᵐ t : ℝ, t ∈ Ioo a b →
            HasDerivAt g (deriv f t * X t * f t ^ (X t - 1)) t) ∧
          ∃ J : Finset ℝ, (∀ s, s ∈ J ↔ s ∈ Ioc a b ∧ X s ≠ Function.leftLim X s) ∧
            g b - g a = inc D (X a) a b + ∑ s ∈ J,
              (f s ^ X s - f s ^ Function.leftLim X s +
                inc D (X s) s b - inc D (Function.leftLim X s) s b) := by sorry

end OMA.S_mo_222862_c2
