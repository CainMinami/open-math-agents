-- corrects: mo-294723
import Mathlib

/-!
Can we prove the epsilon theorems without the axiom of choice?, https://mathoverflow.net/questions/294723
Credit: @pankajarm
Background result: the epsilon calculus and the epsilon theorems themselves are not formalised, and Lean's logic, which has
choice, cannot express that a proof avoids choice.
`main` proves the compactness of derivability used in the comments by Noah Schweber: for any type of formulas
(of any cardinality) and any set `R` of finitary rule instances (premise list, conclusion), `φ` is derivable from a set
of hypotheses `Γ` iff it is derivable from some finite `Δ ⊆ Γ`. So in a proof system given by such rules a statement `Γ ⊢ φ` only ever involves finitely many formulas, even for uncountable `Γ`.
-/

namespace OMA.S_mo_294723_c2

/-- Derivability from hypotheses `Γ` using the rule instances in `R` (axioms are rules without premises). -/
inductive Deriv {F : Type} (R : Set (List F × F)) (Γ : Set F) : F → Prop
  | hyp {φ : F} : φ ∈ Γ → Deriv R Γ φ
  | rule {ps : List F} {φ : F} : (ps, φ) ∈ R → (∀ ψ ∈ ps, Deriv R Γ ψ) → Deriv R Γ φ

theorem main :
    ∀ (F : Type) (R : Set (List F × F)) (Γ : Set F) (φ : F),
      Deriv R Γ φ ↔ ∃ Δ : Finset F, (↑Δ : Set F) ⊆ Γ ∧ Deriv R (↑Δ : Set F) φ := by sorry

end OMA.S_mo_294723_c2
