-- corrects: mo-481782
import Mathlib

/-!
MathOverflow 481782 asks for a structural link between Carathéodory measurability
and centrality. Both are instances of a direct product decomposition in which
the weight on the product is the sum of the two restricted weights.
-/

namespace OMA.S_mo_481782_c2

open MeasureTheory
open scoped ENNReal

variable {L : Type} [Lattice L] [BoundedOrder L] [Compl L]

structure Orthomodular (L : Type) [Lattice L] [BoundedOrder L] [Compl L] : Prop where
  meet : ∀ x : L, x ⊓ xᶜ = ⊥
  join : ∀ x : L, x ⊔ xᶜ = ⊤
  invol : ∀ x : L, xᶜᶜ = x
  anti : Antitone (fun x : L => xᶜ)
  law : ∀ x y : L, x ≤ y → y = x ⊔ (y ⊓ xᶜ)

def Central (q : L) : Prop :=
  ∀ p : L, p = (p ⊓ q) ⊔ (p ⊓ qᶜ)

def Splits (w : L → ℝ≥0∞) (q : L) : Prop :=
  ∀ p : L, w p = w (p ⊓ q) + w (p ⊓ qᶜ)

/-- The canonical cut gives an order isomorphism onto two independent
intervals, with the sum weight on their product. -/
def WeightedProduct (w : L → ℝ≥0∞) (q : L) : Prop :=
  ∃ e : L ≃o (Set.Iic q × Set.Iic qᶜ),
    (∀ p, (e p).1.val = p ⊓ q ∧ (e p).2.val = p ⊓ qᶜ) ∧
    ∀ z, w (e.symm z) = w z.1.val + w z.2.val

/-- For sets the order decomposition is automatic. For an orthogonally
additive weight centrality suffices. For a weight detecting zero even
the numerical splitting alone forces centrality. -/
theorem main :
    (∀ (X : Type) (μ : OuterMeasure X) (A : Set X),
      MeasurableSet[μ.caratheodory] A ↔ WeightedProduct (fun E => μ E) A) ∧
    (∀ (L : Type) [Lattice L] [BoundedOrder L] [Compl L], Orthomodular L →
      ∀ (w : L → ℝ≥0∞) (q : L),
        (WeightedProduct w q ↔ Central q ∧ Splits w q) ∧
        ((∀ x y : L, y ≤ xᶜ → w (x ⊔ y) = w x + w y) →
          (WeightedProduct w q ↔ Central q)) ∧
        ((∀ x : L, w x = 0 ↔ x = ⊥) →
          (WeightedProduct w q ↔ Splits w q))) := by sorry

end OMA.S_mo_481782_c2
