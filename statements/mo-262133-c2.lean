-- corrects: mo-262133
import Mathlib

/-! Without independence even adapted samples can give constant weak error.
Use b(x,z) = z, φ(x) = x² and the same sample in every slot.
All processes below are restricted to nonnegative real times.
https://mathoverflow.net/questions/262133 -/
namespace OMA.S_mo_262133_c2
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff
noncomputable section

def b (p : ℝ × ℝ) : ℝ := p.2
def φ (x : ℝ) : ℝ := x ^ 2
variable {Ω : Type} [MeasurableSpace Ω]

def Z (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (u : Ω) : ℝ :=
  if 1 < t then W 1 u else 0

def F (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (t x : ℝ) : ℝ :=
  ∫ u, b (x, Z W t u) ∂P

def empirical (S : ℕ → ℝ → Ω → ℝ) (N : ℕ) (t x : ℝ) (u : Ω) : ℝ :=
  (∑ i ∈ Finset.range N, b (x, S i t u)) / N

theorem main : ∀ (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ),
    IsBrownianReal W P →
    ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ φ ∧
    ∃ (S : ℕ → ℝ → Ω → ℝ) (X Y : ℝ → Ω → ℝ),
      (∀ i t, 0 ≤ t → HasLaw (S i t) (P.map (Z W t)) P) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u, X t u = W t.toNNReal u +
        ∫ s in Ioc 0 t, F P W s (X s u)) ∧
      Integrable (fun u => φ (X 2 u)) P ∧ Integrable (fun u => φ (Y 2 u)) P ∧
      ∀ N : ℕ, 0 < N →
        (∀ t : ℝ, 0 ≤ t → ∀ u, Y t u = W t.toNNReal u +
          ∫ s in Ioc 0 t, empirical S N s (Y s u) u) ∧
        |(∫ u, φ (X 2 u) ∂P) - ∫ u, φ (Y 2 u) ∂P| = 3 := by sorry
end
end OMA.S_mo_262133_c2
