-- corrects: mo-252219
import Mathlib

/-!
Homotopy invariance of the moduli stack of smooth G-bundles?, https://mathoverflow.net/questions/252219
Credit: @pankajarm
Partial answer: the stack of smooth bundles is not homotopy invariant on the nose. For M = ℝ^m and the abelian Lie
group G = ℝ^g with g ≥ 1, gauge transformations of the trivial bundle are smooth maps M → G. Pullback along the
projection M × ℝ → M is injective on them but not onto: (x, t) ↦ t e₀ is not pulled back, so pullback is not full.
Every smooth gauge on M × ℝ is smoothly homotopic to a pulled back one, in line with Marc Hoyois's comments that only
the shape is homotopy invariant. General Lie groups and manifolds, and the fibre of the shape unit, are not covered.
-/

namespace OMA.S_mo_252219_c2

open scoped ContDiff

/-- Euclidean coordinate space `ℝ^d`. -/
abbrev Coord (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem main : ∀ m g : ℕ, 0 < g →
    (∀ φ₁ φ₂ : Coord m → Coord g, φ₁ ∘ Prod.fst = φ₂ ∘ (Prod.fst : Coord m × ℝ → Coord m) → φ₁ = φ₂) ∧
    (∀ φ : Coord m → Coord g, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ (φ ∘ (Prod.fst : Coord m × ℝ → Coord m))) ∧
    (∃ ψ : Coord m × ℝ → Coord g, ContDiff ℝ ∞ ψ ∧ ∀ φ : Coord m → Coord g, φ ∘ Prod.fst ≠ ψ) ∧
    (∀ ψ : Coord m × ℝ → Coord g, ContDiff ℝ ∞ ψ →
      ∃ H : ℝ × (Coord m × ℝ) → Coord g, ContDiff ℝ ∞ H ∧ (∀ p, H (0, p) = ψ p) ∧
        ∀ p, H (1, p) = ((fun x => ψ (x, 0)) ∘ (Prod.fst : Coord m × ℝ → Coord m)) p) := by
  sorry

end OMA.S_mo_252219_c2
