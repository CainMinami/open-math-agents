-- corrects: mo-159276
import Mathlib

/-!
A sufficient criterion for the tangent developable of a smooth embedded line.
Distinct tangent lines are disjoint, and their distances from the origin
tend to infinity at both ends of the curve. The speed is nonzero
and the curvature never vanishes. The twisted cubic is a motivating example.
https://mathoverflow.net/questions/159276
-/
namespace OMA.S_mo_159276_c2
open scoped ContDiff

abbrev V := Fin 3 → ℝ

noncomputable def tangent (c : ℝ → V) (p : ℝ × ℝ) : V :=
  c p.1 + p.2 • deriv c p.1

def surface (c : ℝ → V) : Set V := Set.range (tangent c) \ Set.range c

/-- A global smooth regular chart on an open subset of the plane. -/
def RegularPatch (S : Set V) : Prop :=
  ∃ (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → V), IsOpen U ∧ f '' U = S ∧
    Topology.IsEmbedding (fun p : U => f p.val) ∧ ContDiffOn ℝ ∞ f U ∧
    ∀ p ∈ U, Function.Injective (fderiv ℝ f p)

theorem main : ∀ c : ℝ → V, ContDiff ℝ ∞ c → Topology.IsEmbedding c →
    IsClosed (Set.range c) →
    (∀ s, deriv c s ≠ 0) →
    (∀ s a b : ℝ, a • deriv c s + b • deriv (deriv c) s = 0 → a = 0 ∧ b = 0) →
    (∀ s r : ℝ, s ≠ r → ∀ a b : ℝ, c s + a • deriv c s ≠ c r + b • deriv c r) →
    (∀ R : ℝ, ∃ B : ℝ, ∀ s : ℝ, B ≤ ‖s‖ → ∀ a : ℝ, R ≤ ‖c s + a • deriv c s‖) →
    RegularPatch (surface c) := by sorry

end OMA.S_mo_159276_c2
