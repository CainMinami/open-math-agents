-- corrects: mo-316075-c2
import Mathlib

/-!
Is a maximal set of rectangles known for which Lebesgue's Differentiation Theorem holds true?
Source: https://mathoverflow.net/questions/316075

For a set of directions `Θ : Set Circle` in the plane `ℂ ≃ ℝ²`, consider the family of all
nondegenerate closed rectangles `rect c u a b` with one side parallel to a direction `u ∈ Θ`.
The property `Diff p Θ` states that for every `f ∈ L^p(ℂ)` and almost every `x ∈ ℂ`, the
averages of `f` over all such rectangles containing `x` converge to `f x` as the diameter of
the rectangle tends to `0`.

Compared to `mo-316075-c2`, which restricted to rectangles centered at `x` and proved only a
conditional maximality statement assuming axis-parallel differentiation and failure for all
directions as unproved hypotheses, this statement:
1. Uses the full uncentered differentiation basis (`x ∈ rect c u a b` with `Metric.diam → 0`).
2. States unconditionally for every `1 < p < ∞` that:
   - axis-parallel rectangles differentiate `L^p` (Jessen–Marcinkiewicz–Zygmund),
   - every finite set of directions differentiates `L^p` (using the rotation and finite-union
     closure structure from `mo-316075-c2`),
   - the full set of all directions fails to differentiate `L^p` (Nikodym/Perron-tree
     counterexample), and
   - no inclusion-maximal set of directions `Θ` exists for which `Diff p Θ` holds.
-/

namespace OMA.S_mo_316075_c3
open MeasureTheory ENNReal

/-- Closed rectangle centered at `c`, with half-side `a` along direction `u` and half-side `b`
along the perpendicular direction `I * u`. -/
def rect (c : ℂ) (u : Circle) (a b : ℝ) : Set ℂ :=
  {z | |((z - c) * (starRingEnd ℂ) u).re| ≤ a ∧ |((z - c) * (starRingEnd ℂ) u).im| ≤ b}

/-- Lebesgue differentiation for `L^p(ℂ)` over all nondegenerate closed rectangles containing `x`
with a side parallel to a direction in `Θ`, as their diameter tends to `0`. -/
def Diff (p : ℝ≥0∞) (Θ : Set Circle) : Prop :=
  ∀ f : ℂ → ℝ, MemLp f p volume → ∀ᵐ x : ℂ, ∀ ε > 0, ∃ δ > 0,
    ∀ u ∈ Θ, ∀ c : ℂ, ∀ a b : ℝ,
      0 < a → 0 < b → x ∈ rect c u a b → Metric.diam (rect c u a b) ≤ δ →
      |(⨍ z in rect c u a b, f z) - f x| < ε

theorem main :
    ∀ p : ℝ≥0∞, 1 < p → p ≠ ⊤ →
      Diff p {1} ∧
      (∀ Θ : Set Circle, Θ.Finite → Diff p Θ) ∧
      ¬ Diff p Set.univ ∧
      ¬ ∃ Θ : Set Circle, Maximal (Diff p) Θ := by sorry

end OMA.S_mo_316075_c3
