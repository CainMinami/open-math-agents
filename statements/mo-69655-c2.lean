-- corrects: mo-69655
import Mathlib

/-!
MathOverflow 69655, Asaf Karagila. A uniform diagonal principle.

Both the test point d y and the operation F are chosen before the rank.
At each test point F U reverses the corresponding section of U, even for
arbitrary relations. The same operation preserves every indicated ambiguous
class. Thus a universal U would have to list F U at some y, contradicting
the test at d y. This gives a single argument including level two.
-/

namespace OMA.S_mo_69655_c2

open Classical in
/-- Additive Borel hierarchy with open sets at level one. -/
noncomputable def SigmaBorel {X : Type} [TopologicalSpace X]
    (a : Ordinal.{0}) (s : Set X) : Prop :=
  if 1 < a then
    ∃ f : ℕ → Set X, (∀ n, ∃ b : Set.Ioo 0 a, SigmaBorel b.1 (f n)ᶜ) ∧ s = ⋃ n, f n
  else IsOpen s
termination_by a
decreasing_by exact b.2.2

def DeltaBorel {X : Type} [TopologicalSpace X] (a : Ordinal.{0}) (s : Set X) : Prop :=
  SigmaBorel a s ∧ SigmaBorel a sᶜ

open scoped Ordinal in
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [Uncountable X]
      (Y : Type) [TopologicalSpace Y] [PolishSpace Y],
      ∃ (d : Y → X) (F : Set (Y × X) → Set X),
        (∀ U : Set (Y × X), ∀ y : Y, d y ∈ F U ↔ (y, d y) ∉ U) ∧
        ∀ a : Ordinal.{0}, 1 < a → a < Ordinal.omega 1 →
          ∀ U : Set (Y × X), DeltaBorel a U → DeltaBorel a (F U) := by
  sorry

end OMA.S_mo_69655_c2
