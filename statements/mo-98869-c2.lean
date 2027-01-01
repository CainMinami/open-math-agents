-- corrects: mo-98869
import Mathlib

/-!
MathOverflow 98869 asks for an elementary ergodic interpretation of uniformity.
A random group element sampled by any invariant mean sends a point uniformly
over a finite transitive space. More generally, in a probability preserving
system, the chance of a positive-measure return is at least the mass of the
event. The group itself may be infinite. Amenability is expressed by the
existence of a left invariant finitely additive probability on all subsets.
-/

namespace OMA.S_mo_98869_c2
open MeasureTheory

structure Mean (G : Type) [Group G] where
  mass : Set G → ℝ
  nonneg : ∀ S, 0 ≤ mass S
  total : mass Set.univ = 1
  add : ∀ S T, Disjoint S T → mass (S ∪ T) = mass S + mass T
  inv : ∀ (g : G) (S : Set G), mass {x | g * x ∈ S} = mass S

def translate {G X : Type} [Group G] [MulAction G X] (g : G) (A : Set X) : Set X :=
  {x | g⁻¹ • x ∈ A}

theorem main :
    ∀ (G : Type) [Group G] [Countable G] (m : Mean G),
      (∀ (X : Type) [Fintype X] [MulAction G X] [MulAction.IsPretransitive G X]
        (x y : X), m.mass {g | g • x = y} = 1 / (Fintype.card X : ℝ)) ∧
      ∀ (X : Type) [MeasurableSpace X] [MulAction G X]
        (μ : Measure X) [IsProbabilityMeasure μ],
        (∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) →
        ∀ A : Set X, MeasurableSet A → 0 < μ A →
          μ.real A ≤ m.mass {g : G | 0 < μ (A ∩ translate g A)} := by sorry

end OMA.S_mo_98869_c2
