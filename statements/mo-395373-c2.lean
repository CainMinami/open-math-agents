-- corrects: mo-395373
import Mathlib

/-!
MathOverflow 395373. We restore image convergence to f x in the edited
condition (3), retaining its quantification over all sequences tending to x.
The rooted tree is the unfolding of a successor relation from r. Its vertices
are finite walks starting at r, labelled by their last state. This allows
arbitrary branching (take states to be vertices of the original tree).
Finite maximal walks end at a state with empty label by the density condition,
so their closure intersections are empty.
-/
namespace OMA.S_mo_395373_c2
open Set Filter Topology

def TreeContinuous {X Y : Type} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∃ (A : Type) (r : A) (child : A → A → Prop) (G : A → Set X),
    (∀ a, IsOpen (G a)) ∧ Dense (G r) ∧
    (∀ a, G a ⊆ closure (⋃ b, ⋃ (_ : child a b), G b)) ∧
    ∀ p : ℕ → A, p 0 = r → (∀ n, child (p n) (p (n+1))) →
      ∀ x : X, (∀ n, x ∈ closure (G (p n))) → ∀ u : ℕ → X,
        Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 (f x))

/-- Tree continuity is equivalent to continuity at a residual set of points. -/
theorem main : ∀ {X Y : Type} [MetricSpace X] [MetricSpace Y] (f : X → Y),
    TreeContinuous f ↔ IsMeagre {x | ¬ ContinuousAt f x} := by sorry
end OMA.S_mo_395373_c2
