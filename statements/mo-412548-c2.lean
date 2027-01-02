-- corrects: mo-412548
import Mathlib

/-!
For the complex Hahn field with its usual real-valued norm, every nonzero
constant has leading exponent zero, hence norm one. The hypotheses below
abstract this fact for positive integers and the existence of a monomial
of norm greater than one. A property of Hausdorff spaces like compactness
must in particular be invariant under homeomorphisms of subspaces.
-/
namespace OMA.S_mo_412548_c2

theorem main : ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K],
    (∀ n : ℕ, n ≠ 0 → ‖(n : K)‖ = 1) →
    ¬ ∃ P : Set K → Prop,
      (∀ s t : Set K, Nonempty (s ≃ₜ t) → (P s ↔ P t)) ∧
      (∀ s, P s ↔ IsClosed s ∧ Bornology.IsBounded s) := by sorry

end OMA.S_mo_412548_c2
