-- corrects: mo-316075
import Mathlib

/-!
Is a maximal set of rectangles known for which Lebesgue's Differentiation Theorem holds true?
https://mathoverflow.net/questions/316075
Credit: @pankajarm
The plane is `ℂ`; `rect x u a b` is the closed rectangle centred at `x` with half-sides `a` along the direction
`u` (a unit complex number) and `b` across it. `Diff p Θ` is the property in the question: for every `f` in `L^p`
and almost every `x`, the averages of `f` over the rectangles at `x` with direction in `Θ` tend to `f x` as both
sides tend to 0. The parent compares rectangles with balls and has no direction sets.
Proved: `Diff p` passes to subsets, to finite unions, and is invariant under rotation. Hence, if it holds for rectangles
parallel to the axes, it holds for every finite set of directions, and the only possible inclusion-maximal
good set of directions is the set of all directions. So if that full set is bad, no maximal set exists.
Conditional answer: the two classical facts, that axis-parallel rectangles are good for `1 < p` and that
all rectangles are bad, are quoted in the question and are hypotheses here, not proved. Which infinite sets
of directions are good is not covered.
-/

namespace OMA.S_mo_316075_c2
open MeasureTheory ENNReal

/-- Closed rectangle centred at `x`, half-side `a` in direction `u`, half-side `b` across. -/
def rect (x : ℂ) (u : Circle) (a b : ℝ) : Set ℂ :=
  {z | |((z - x) * (starRingEnd ℂ) u).re| ≤ a ∧ |((z - x) * (starRingEnd ℂ) u).im| ≤ b}

/-- Lebesgue differentiation for `L^p` and rectangles with directions in `Θ`. -/
def Diff (p : ℝ≥0∞) (Θ : Set Circle) : Prop :=
  ∀ f : ℂ → ℝ, MemLp f p volume → ∀ᵐ x : ℂ, ∀ ε > 0, ∃ δ > 0, ∀ u ∈ Θ, ∀ a b : ℝ,
    0 < a → a ≤ δ → 0 < b → b ≤ δ → |(⨍ z in rect x u a b, f z) - f x| < ε

theorem main :
    ∀ p : ℝ≥0∞,
      (∀ Θ Θ' : Set Circle, Θ ⊆ Θ' → Diff p Θ' → Diff p Θ) ∧
      (∀ Θ Θ' : Set Circle, Diff p Θ → Diff p Θ' → Diff p (Θ ∪ Θ')) ∧
      (∀ (Θ : Set Circle) (v : Circle), Diff p ((fun u => v * u) '' Θ) ↔ Diff p Θ) ∧
      (Diff p {1} →
        (∀ Θ : Set Circle, Θ.Finite → Diff p Θ) ∧
        (∀ Θ : Set Circle, Maximal (Diff p) Θ ↔ Θ = Set.univ ∧ Diff p Set.univ) ∧
        (¬ Diff p Set.univ → ¬ ∃ Θ : Set Circle, Maximal (Diff p) Θ)) := by sorry

end OMA.S_mo_316075_c2
