-- corrects: arxiv-2009.04585
import Mathlib

/-!
# Arc lifting for two-dimensional simplicial toric quotients: all lattice points lift iff the index is one

Source: https://arxiv.org/abs/2009.04585
Credit: @pankajarm; Matthew Satriano and Jeremy Usatine, whose Conjecture says that almost all arcs
lift when the stabilizers are special, and whose toric analysis reduces lifting to lattice points.

Background result, the combinatorial core of a toy toric case. For a simplicial cone in `ℤ²` with
integer rays `v₁, v₂` (nonzero determinant `d`), torus arcs of the toric surface correspond to
lattice points of the real cone, and an arc lifts to the toric quotient stack exactly when its
lattice point is an `ℕ`-combination of `v₁, v₂`. We prove: every lattice point of the real cone is
an `ℕ`-combination of `v₁, v₂` if and only if `d = ±1`, i.e. the stabilizer `μ_|d|` is trivial.
The dictionary between arcs and lattice points and the general conjectures are not covered.
-/

namespace OMA.S_arxiv_2009_04585_c2

/-- The determinant of the two rays. -/
def det (v₁ v₂ : ℤ × ℤ) : ℤ := v₁.1 * v₂.2 - v₁.2 * v₂.1

/-- `w` lies in the real cone spanned by `v₁` and `v₂`. -/
def InCone (v₁ v₂ w : ℤ × ℤ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (w.1 : ℝ) = a * v₁.1 + b * v₂.1 ∧ (w.2 : ℝ) = a * v₁.2 + b * v₂.2

/-- `w` is a nonnegative integer combination of `v₁` and `v₂` (the arc lifts). -/
def Lifts (v₁ v₂ w : ℤ × ℤ) : Prop :=
  ∃ p q : ℕ, w.1 = p * v₁.1 + q * v₂.1 ∧ w.2 = p * v₁.2 + q * v₂.2

theorem main : ∀ v₁ v₂ : ℤ × ℤ, det v₁ v₂ ≠ 0 →
    ((∀ w : ℤ × ℤ, InCone v₁ v₂ w → Lifts v₁ v₂ w) ↔ (det v₁ v₂ = 1 ∨ det v₁ v₂ = -1)) := by
  sorry

end OMA.S_arxiv_2009_04585_c2
