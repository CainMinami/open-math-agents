-- corrects: mo-418802
import Mathlib

/-!
Surreal numbers and the ultrafilter lemma, https://mathoverflow.net/questions/418802
Credit: @pankajarm

Background result: the two constructions behind James Hanson's comments, for the Boolean part of
`(X, P(X), ∈)`. A star map `* : Set X → Set S` preserving `univ`, `∩` and complements, with a
point `ξ` outside every `*{x}`, gives the nonprincipal ultrafilter `{A | ξ ∈ *A}`. Conversely a
nonprincipal ultrafilter `U` gives such a star map (on `X → X`, `*A = {f | f ∈ A U-almost
everywhere}`) with standard points `ι x ∈ *A ↔ x ∈ A` and `ξ ∈ *A ↔ A ∈ U`.
Not covered: surreal numbers, transfer for full first-order logic, and any comparison of set
theoretic strength (Lean's logic includes choice).
-/

namespace OMA.S_mo_418802_c2

/-- `star` preserves `univ`, binary intersections and complements. -/
def IsStarMap {X S : Type} (star : Set X → Set S) : Prop :=
  star Set.univ = Set.univ ∧ (∀ A B, star (A ∩ B) = star A ∩ star B) ∧ ∀ A, star Aᶜ = (star A)ᶜ

theorem main :
    (∀ (X S : Type) (star : Set X → Set S) (ξ : S), IsStarMap star → (∀ x, ξ ∉ star {x}) →
      ∃ U : Ultrafilter X, (∀ A, A ∈ U ↔ ξ ∈ star A) ∧ ∀ x, ({x} : Set X) ∉ U) ∧
    (∀ (X : Type) (U : Ultrafilter X), (∀ x, ({x} : Set X) ∉ U) →
      ∃ (S : Type) (star : Set X → Set S) (ι : X → S) (ξ : S), IsStarMap star ∧
        (∀ A x, ι x ∈ star A ↔ x ∈ A) ∧ (∀ A, ξ ∈ star A ↔ A ∈ U) ∧ ∀ x, ξ ∉ star {x}) := by
  sorry

end OMA.S_mo_418802_c2
