-- corrects: arxiv-2602.18215
import Mathlib

/-!
On the shape of minimizers for the periodic nonlocal perimeter in ℝ², https://arxiv.org/abs/2602.18215 (Renzo Bruera)

Conjecture supported by the paper: "in the range of large areas, minimizers of the periodic nonlocal isoperimetric problem
[...] are all straight bands", where the energy of a set E that is 2π-periodic in z₁ is
P_α[E] = ∫_{E ∩ Ω} ∫_{Eᶜ} |x - y|^(-2-α) dx dy, with Ω = {-π < z₁ < π} and 0 < α < 1, at prescribed area of E ∩ Ω.

Partial answer: `main` proves that the straight band is a minimizer among all competitors that do not depend on z₁. For every
measurable T ⊆ ℝ of finite measure m, the set {z₂ ∈ T} (any union of horizontal bands, for example) has energy at least
that of the single band {|z₂| < m / 2}, which has the same area 2πm in Ω. This holds for every area, not only for large ones.
Not covered: competitors that depend on z₁, which are the heart of the conjecture, and uniqueness of the minimizer.
The fact is a one-dimensional rearrangement inequality of Riesz type; the proof here is a direct one. We did not check
whether it is stated in the literature.

Model: the energy is a Lebesgue integral with values in [0, ∞], so no integrability assumption is hidden; the kernel is written
with the Euclidean norm √(z₁² + z₂²) on ℝ × ℝ.

The parent stated only an elementary limit from calculus, without any perimeter.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2602_18215_c2

open MeasureTheory Set

/-- The kernel `|z|^(-2-α)`. -/
noncomputable def K (α : ℝ) (z : ℝ × ℝ) : ENNReal :=
  ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ (-2 - α))

/-- The period strip. -/
def Ω : Set (ℝ × ℝ) := {z | -Real.pi < z.1 ∧ z.1 < Real.pi}

/-- The periodic nonlocal perimeter. -/
noncomputable def perimeter (α : ℝ) (E : Set (ℝ × ℝ)) : ENNReal :=
  ∫⁻ x in E ∩ Ω, ∫⁻ y in Eᶜ, K α (x - y)

/-- The set of all points with second coordinate in `T`. -/
def layers (T : Set ℝ) : Set (ℝ × ℝ) := {z | z.2 ∈ T}

theorem main : ∀ (α : ℝ), 0 < α → α < 1 → ∀ (m : ℝ), 0 ≤ m → ∀ T : Set ℝ, MeasurableSet T →
    volume T = ENNReal.ofReal m →
      volume (layers T ∩ Ω) = volume (layers (Ioo (-(m / 2)) (m / 2)) ∩ Ω) ∧
      perimeter α (layers (Ioo (-(m / 2)) (m / 2))) ≤ perimeter α (layers T) := by sorry

end OMA.S_arxiv_2602_18215_c2
