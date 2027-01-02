-- corrects: arxiv-2501.12865
import Mathlib

/-!
On nodal solutions with a prescribed number of nodes for a Kirchhoff-type problem, https://arxiv.org/abs/2501.12865
(Haining Fan, Marco Squassina, Jianjun Zhang)

Question: for 2 < p < 4, the case left open by Deng, Peng and Shuai, does
  -(a + b ∫|∇u|²) Δu + V(x) u = |u|^(p-2) u in ℝ³
have, for every k, a radial solution that changes sign exactly k times? (The paper answers this for small b > 0.)

Partial answer: `main` settles the constant potential V = V₀ by a complete reduction to the local equation. For all a > 0,
b ≥ 0, V₀, p and k, the Kirchhoff equation has a radial C² solution in H¹ with exactly k nodal spheres
if and only if the local equation -Δv + V₀ v = |v|^(p-2) v has one; no smallness of b is needed and p in (2, 4) is not special.
Moreover every local solution v gives the Kirchhoff solution x ↦ v(x / t), where t is the positive root of t² = a + b t ∫|∇v|².
Not covered: existence for the local equation is not proved here (for V₀ > 0 and 2 < p < 6 it is the classical theorem of
Bartsch-Willem and Cao-Zhu cited in the paper), and non-constant V, where this scaling fails, is not treated.
The scaling is well known for the autonomous Kirchhoff equation.

Model: solutions are classical (C²) functions with u² and |∇u|² integrable on `EuclideanSpace ℝ (Fin 3)`, `Δ` is Mathlib's Laplacian. `HasNodes k u` says that the
zero set is the union of k spheres centred at 0 with distinct positive radii and that the sign alternates from shell to shell.

The parent stated only an algebraic inequality between energies, with no function u in it.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2501_12865_c2

open MeasureTheory InnerProductSpace
open scoped Laplacian

abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The Dirichlet integral `∫ |∇u|²`. -/
noncomputable def dirichlet (u : R3 → ℝ) : ℝ := ∫ x, ‖fderiv ℝ u x‖ ^ 2

/-- Radial classical solutions in `H¹`; `a = 1`, `b = 0` is the local equation. -/
def IsRadialSolution (a b V₀ p : ℝ) (u : R3 → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ (∀ x y, ‖x‖ = ‖y‖ → u x = u y) ∧ Integrable (fun x => u x ^ 2) ∧
    Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) ∧
    ∀ x, -((a + b * dirichlet u) * Δ u x) + V₀ * u x = |u x| ^ (p - 2) * u x

/-- Exactly `k` nodal spheres, with a change of sign across each of them. -/
def HasNodes (k : ℕ) (u : R3 → ℝ) : Prop :=
  ∃ r : Fin k → ℝ, StrictMono r ∧ (∀ i, 0 < r i) ∧ (∀ x, u x = 0 ↔ ∃ i, ‖x‖ = r i) ∧
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ x, u x ≠ 0 → 0 < σ * (-1) ^ (Nat.card {i // r i < ‖x‖}) * u x

theorem main : ∀ (a b V₀ p : ℝ) (k : ℕ), 0 < a → 0 ≤ b →
    ((∃ u, IsRadialSolution a b V₀ p u ∧ HasNodes k u) ↔
      ∃ v, IsRadialSolution 1 0 V₀ p v ∧ HasNodes k v) ∧
    ∀ v, IsRadialSolution 1 0 V₀ p v → HasNodes k v →
      ∃! t : ℝ, 0 < t ∧ t ^ 2 = a + b * (t * dirichlet v) ∧
        IsRadialSolution a b V₀ p (fun x => v (t⁻¹ • x)) ∧ HasNodes k (fun x => v (t⁻¹ • x)) := by sorry

end OMA.S_arxiv_2501_12865_c2
