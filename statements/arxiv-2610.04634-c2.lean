-- corrects: arxiv-2610.04634
import Mathlib

/-!
# The fundamental group calculation behind the Luttinger surgery counterexample

Source: https://arxiv.org/abs/2610.04634 (R. İnanç Baykur, *Exotic S² × S² candidates that are just fake*),
proof of the theorem in the section "Luttinger surgery and symplectic asphericity". The site question:
does Luttinger surgery preserve symplectic asphericity? The paper answers no: for Matsumoto's genus-2
Lefschetz fibration `V`, the fiber sum `X = V #_{Σ₂} (Σ₂ × Σ_h)` carries a symplectically aspherical
Gompf-Thurston form, and a Luttinger surgery on a Lagrangian torus gives `X_T` with no such form.
Credit: @pankajarm

This is a background result: it formalizes the group theory at the start of that proof. `main` proves
that the quotient of `π₁(Σ₂) = ⟨a₁, b₁, a₂, b₂ | [a₁,b₁][a₂,b₂]⟩` by the vanishing-cycle relations the
paper lists (`a₁ = a₂⁻¹`, `b₁ = b₂⁻¹`, `[a₂,b₂] = 1`) is isomorphic to `ℤ²`, with `a₂ ↦ (1,0)`,
`b₂ ↦ (0,1)`, `a₁ ↦ (-1,0)`, `b₁ ↦ (0,-1)`; and that the two coordinate classes `p, q` give
`Σᵢ (p(aᵢ) q(bᵢ) - p(bᵢ) q(aᵢ)) = 2`, the paper's value of `⟨p ∪ q, [Σ₂]⟩`. Not covered: that these
are the relations of Matsumoto's fibration, the Gompf-Thurston form, the surgery, and the
classifying-space argument that `X_T` has no symplectically aspherical form; the question's answer
itself is not formalized here.

Earlier edition. The edition arxiv-2610.04634 (flag of 2026-12-13, citing PR 192098) states the group
calculation in the proof of the paper's Lemma 5 (two free-group endomorphisms), a different step.
Earlier work. The computation is the paper's (Baykur); the paper takes `V` as `X₂` of Baykur-Korkmaz.
No earlier Lean proof found (no GitHub search run: project rule for this pool).
-/

namespace OMA.S_arxiv_2610_04634_c2

/-- The fiber generator `a₁` of `π₁(Σ₂)`, as a free-group word (generator `0`). -/
abbrev a₁ : FreeGroup (Fin 4) := FreeGroup.of 0
/-- The fiber generator `b₁` (generator `1`). -/
abbrev b₁ : FreeGroup (Fin 4) := FreeGroup.of 1
/-- The fiber generator `a₂` (generator `2`). -/
abbrev a₂ : FreeGroup (Fin 4) := FreeGroup.of 2
/-- The fiber generator `b₂` (generator `3`). -/
abbrev b₂ : FreeGroup (Fin 4) := FreeGroup.of 3

/-- The relations of `π₁(V)`: the surface relation `[a₁,b₁][a₂,b₂] = 1` of `π₁(Σ₂)` and the
vanishing-cycle relations `a₁ = a₂⁻¹`, `b₁ = b₂⁻¹`, `[a₂,b₂] = 1`. -/
def rels : Set (FreeGroup (Fin 4)) :=
  {a₁ * b₁ * a₁⁻¹ * b₁⁻¹ * (a₂ * b₂ * a₂⁻¹ * b₂⁻¹), a₁ * a₂, b₁ * b₂, a₂ * b₂ * a₂⁻¹ * b₂⁻¹}

theorem main : ∃ e : PresentedGroup rels ≃* Multiplicative (ℤ × ℤ),
    e (PresentedGroup.of 2) = Multiplicative.ofAdd (1, 0) ∧
    e (PresentedGroup.of 3) = Multiplicative.ofAdd (0, 1) ∧
    e (PresentedGroup.of 0) = Multiplicative.ofAdd (-1, 0) ∧
    e (PresentedGroup.of 1) = Multiplicative.ofAdd (0, -1) ∧
    (let p : Fin 4 → ℤ := fun i => (Multiplicative.toAdd (e (PresentedGroup.of i))).1
     let q : Fin 4 → ℤ := fun i => (Multiplicative.toAdd (e (PresentedGroup.of i))).2
     p 0 * q 1 - p 1 * q 0 + (p 2 * q 3 - p 3 * q 2) = 2) := by
  sorry

end OMA.S_arxiv_2610_04634_c2
