-- corrects: mo-285933
import Mathlib

/-!
Puncturing a curve and étale fundamental groups, https://mathoverflow.net/questions/285933
Credit: @pankajarm

For a genus g curve X over ℂ punctured at x, the group π₁(X − x) is free on α₁, β₁, ..., α_g, β_g and
a small loop around x is the word w = [α₁,β₁]⋯[α_g,β_g] (this topological input and Riemann existence are
used to model the question, not proved here; the answer below is relative to this dictionary). Finite étale covers of X − x are finite sets with an action of
this free group; connected means transitive; the ramification indices over x are the cycle lengths of w.
`main`: (1) for every genus g > 0 and every n > 0 there is a connected cover of degree n² with all
ramification indices over x equal to n. So the image of the inertia group has elements of every finite order
in finite quotients: the map asked about is nonzero (even injective on the profinite inertia group), and the
cover does not extend to X when n > 1. (2) A finite quotient kills w exactly when it factors through
π₁(X), the free group modulo w, i.e. when the cover extends. (3) Abelian quotients always kill w, so no
abelian cover detects the puncture.
The idea that w is a nontrivial product of commutators in a free group is from Donu Arapura's answer.
-/

namespace OMA.S_mo_285933_c2

open scoped commutatorElement

/-- The fundamental group of a genus `g` surface minus a point: free on `αᵢ = (i, false)`, `βᵢ = (i, true)`. -/
abbrev PuncturedGroup (g : ℕ) : Type := FreeGroup (Fin g × Bool)

/-- The loop around the puncture, `[α₁,β₁]⋯[α_g,β_g]`. -/
def loop (g : ℕ) : PuncturedGroup g :=
  (List.ofFn fun i : Fin g => ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆).prod

/-- The fundamental group of the complete curve: fill in the puncture by killing the loop. -/
abbrev CompleteGroup (g : ℕ) : Type := PuncturedGroup g ⧸ Subgroup.normalClosure {loop g}

theorem main :
    (∀ g n : ℕ, 0 < g → 0 < n →
      ∃ (F : Type) (_ : Fintype F) (φ : PuncturedGroup g →* Equiv.Perm F),
        Fintype.card F = n ^ 2 ∧
        (∀ x y : F, ∃ γ : PuncturedGroup g, φ γ x = y) ∧
        ∀ x : F, Function.minimalPeriod (φ (loop g)) x = n) ∧
    (∀ (g : ℕ) (Q : Type) [Group Q] (φ : PuncturedGroup g →* Q),
      φ (loop g) = 1 ↔
        ∃ ψ : CompleteGroup g →* Q, φ = ψ.comp (QuotientGroup.mk' _)) ∧
    (∀ (g : ℕ) (Q : Type) [CommGroup Q] (φ : PuncturedGroup g →* Q), φ (loop g) = 1) := by sorry

end OMA.S_mo_285933_c2
