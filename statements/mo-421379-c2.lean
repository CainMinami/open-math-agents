-- corrects: mo-421379
import Mathlib

/-!
MathOverflow 421379. Use the directed cost of the part of A missing from B.
Intersecting with b ignores everything outside b, so the right adjoint
allows all of that region for free. Even modulo mutual zero distance,
a set missing a region of positive measure cannot have a left inverse.
In contrast, symmetry makes the counit at the unit a two-way zero.
-/
namespace OMA.S_mo_421379_c2
open MeasureTheory
open scoped ENNReal

def ClosedTaxicab (X : Type) (d : X → X → ℝ≥0∞)
    (m : X → X → X) (e : X) (r : X → X → X) : Prop :=
  (∀ x, d x x = 0) ∧
  (∀ x y z, d x z ≤ d x y + d y z) ∧
  (∀ a b x y, d (m a x) (m b y) ≤ d a b + d x y) ∧
  (∀ a b c, d (m (m a b) c) (m a (m b c)) = 0 ∧
    d (m a (m b c)) (m (m a b) c) = 0) ∧
  (∀ a, d (m e a) a = 0 ∧ d a (m e a) = 0 ∧
    d (m a e) a = 0 ∧ d a (m a e) = 0) ∧
  (∀ b y z, d (r b y) (r b z) ≤ d y z) ∧
  (∀ a b c, d (m a b) c = d a (r b c))

theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
      let d := fun A B : Set Ω => μ (A \ B)
      ClosedTaxicab (Set Ω) d (fun A B => A ∩ B) Set.univ (fun b c => bᶜ ∪ c) ∧
      ∀ b : Set Ω, (∃ a : Set Ω, d (a ∩ b) Set.univ = 0 ∧
        d Set.univ (a ∩ b) = 0) ↔ μ bᶜ = 0) ∧
    (∀ (X : Type) (d : X → X → ℝ≥0∞) (m : X → X → X) (e : X) (r : X → X → X),
      ClosedTaxicab X d m e r → (∀ x y, d x y = d y x) →
      ∀ b, d (m (r b e) b) e = 0 ∧ d e (m (r b e) b) = 0) := by sorry

end OMA.S_mo_421379_c2
