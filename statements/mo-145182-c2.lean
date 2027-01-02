-- corrects: mo-145182
import Mathlib

namespace OMA.S_mo_145182_c2

/-- For every fixed infinite index set, the universal summability property is
equivalent to Hausdorff separation and finite coordinate dependence of every
continuous left linear functional on the countable product with product topology. -/
theorem main : ∀ (R I : Type) [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [Infinite I],
    (∀ x : I → R, (∀ a : I → R, Summable (fun i => a i * x i)) →
      (Function.support x).Finite) ↔
    T2Space R ∧ ∀ L : (ℕ → R) →L[R] R, ∃ s : Finset ℕ,
      ∀ a b : ℕ → R, (∀ i ∈ s, a i = b i) → L a = L b := by sorry

end OMA.S_mo_145182_c2
