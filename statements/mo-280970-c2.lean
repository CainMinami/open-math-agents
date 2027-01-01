-- corrects: mo-280970
import Mathlib

/-!
MathOverflow 280970 asks for a general construction with respect to bivariate
laws. We give the finite-degree L² expansion for every degree bound, including
the two shifted Gaussian models below. A polynomial belongs to the space if
the whole polynomial is square integrable. In particular we do not assume
moments of all orders for Student's t. Orthogonality is for the joint law.
-/

namespace OMA.S_mo_280970_c2
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

abbrev Plane := ℝ × ℝ

def polys (d : ℕ) : Submodule ℝ (Plane → ℝ) :=
  Submodule.span ℝ (Set.range fun ij : {p : Fin (d+1) × Fin (d+1) //
      p.1.val + p.2.val ≤ d} =>
    fun z : Plane => z.1 ^ ij.val.1.val * z.2 ^ ij.val.2.val)

/-- The two components of each normal pair have correlation ρ for |ρ| < 1. -/
def normalPair (ρ : ℝ) (z : Plane) : Plane :=
  (z.1, ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2)

def iidPair : Measure Plane :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- Sums of squares of independent shifted normal pairs. -/
def chiLaw (m : ℕ) (ρ : ℝ) (δ : Fin m → Plane) : Measure Plane :=
  (Measure.pi (fun _ : Fin m => iidPair)).map fun z =>
    (∑ i, ((normalPair ρ (z i)).1 + (δ i).1)^2,
     ∑ i, ((normalPair ρ (z i)).2 + (δ i).2)^2)

/-- Shifted normal pair divided by a common independent chi scale.
The gamma parameters are shape and rate. -/
def tLaw (ν ρ : ℝ) (δ : Plane) : Measure Plane :=
  (iidPair.prod (gammaMeasure (ν / 2) (1 / 2))).map fun z =>
    (((normalPair ρ z.1).1 + δ.1) / Real.sqrt (z.2 / ν),
     ((normalPair ρ z.1).2 + δ.2) / Real.sqrt (z.2 / ν))

/-- Polynomial representatives, exact reconstruction, and the normal
equations for the least-squares expansion of any square-integrable target. -/
def HasExpansion (μ : Measure Plane) : Prop :=
  ∀ d : ℕ, ∃ (n : ℕ) (P : Fin n → Plane → ℝ) (e : Fin n → Lp ℝ 2 μ),
    (∀ i, P i ∈ polys d ∧ e i =ᵐ[μ] P i) ∧ Orthonormal ℝ e ∧
    ∀ p ∈ polys d, ∀ hp : MemLp p 2 μ,
      (∑ i, ⟪e i, hp.toLp p⟫ • e i) = hp.toLp p ∧
      ∀ f : Lp ℝ 2 μ, ⟪hp.toLp p, f - ∑ i, ⟪e i, f⟫ • e i⟫ = 0

theorem main :
    (∀ μ : Measure Plane, HasExpansion μ) ∧
    (∀ m : ℕ, 0 < m → ∀ ρ : ℝ, |ρ| < 1 → ∀ δ : Fin m → Plane,
      HasExpansion (chiLaw m ρ δ)) ∧
    (∀ ν : ℝ, 0 < ν → ∀ ρ : ℝ, |ρ| < 1 → ∀ δ : Plane,
      HasExpansion (tLaw ν ρ δ)) := by
  sorry

end
end OMA.S_mo_280970_c2
