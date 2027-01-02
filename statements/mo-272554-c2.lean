-- corrects: mo-272554
import Mathlib

/-!
MathOverflow 272554. A common explanation by covering spaces.

A component covered by a space contracting to the chosen lift has no higher
homotopy. For such targets the only obstruction to based nullhomotopy is
the induced map on loops. Path connectedness and local path connectedness
suffice for the lifting criterion, so no cell structure is needed.

For the two-point sphere the covering can be taken separately on each
component. Free homotopy still distinguishes the two constants. For the
circle the exponential covering gives the degree-one case. The higher
group conclusion excludes any target with nonzero π₃, in particular the
Hopf class cited as a given in the question.
-/
namespace OMA.S_mo_272554_c2

open ContinuousMap

/-- The covering need only meet the chosen component. -/
def HasPointedCover {Y : Type} [TopologicalSpace Y] (y : Y) : Prop :=
  ∃ (E : Type) (_ : TopologicalSpace E) (p : E → Y) (e : E),
    IsCoveringMap p ∧ p e = y ∧
    (ContinuousMap.id E).HomotopicRel (ContinuousMap.const E e) {e}

theorem main :
    (∀ (Y : Type) [TopologicalSpace Y] (y : Y), HasPointedCover y →
      (∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
        [LocallyPathConnectedSpace X] (x : X) (f : C(X, Y)), f x = y →
        (f.HomotopicRel (ContinuousMap.const X y) {x} ↔
          ∀ γ : Path x x, (γ.map f.continuous).Homotopic (Path.refl (f x)))) ∧
      (∀ n : ℕ, Subsingleton (HomotopyGroup.Pi (n + 2) Y y))) ∧
    (∀ (D : Type) [TopologicalSpace D] [DiscreteTopology D],
      (∀ d : D, HasPointedCover d) ∧
      ∀ (X : Type) [TopologicalSpace X] [ConnectedSpace X] (x : X)
        (f g : C(X, D)), f = ContinuousMap.const X (f x) ∧
          (f.Homotopic g ↔ f x = g x)) ∧
    (∀ z : Circle, HasPointedCover z) ∧
    (∀ (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X]
      [LocallyPathConnectedSpace X] (x : X) (f : C(X, Circle)),
      f.HomotopicRel (ContinuousMap.const X (f x)) {x} ∧
      ∀ g : C(X, Circle), f.Homotopic g) := by sorry

end OMA.S_mo_272554_c2
