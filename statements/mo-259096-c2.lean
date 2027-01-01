-- corrects: mo-259096
import Mathlib

/-!
For a finite p-group in characteristic p, construct W on M × M by an
upper triangular action. The inclusion and projection below are the first
inclusion and second projection. Equivariance and k-linearity together
are precisely linearity over the group algebra. No choice of a nonzero
extension class is required as input.
-/
namespace OMA.S_mo_259096_c2

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
      (G : Type) [Group G] [Finite G] (_ : IsPGroup p G)
      (M : Type) [AddCommGroup M] [Module k M] [FiniteDimensional k M]
      (ρ : Representation k G M),
      ¬ Module.Projective (MonoidAlgebra k G) ρ.asModule →
      ∃ (c : G → Module.End k M) (W : Representation k G (M × M)),
        (∀ g x y, W g (x, y) = (ρ g x + c g (ρ g y), ρ g y)) ∧
        (∀ g x, W g (x, 0) = (ρ g x, 0)) ∧
        (∀ g z, (W g z).2 = ρ g z.2) ∧
        Function.Injective (LinearMap.inl k M M) ∧
        LinearMap.range (LinearMap.inl k M M) = LinearMap.ker (LinearMap.snd k M M) ∧
        Function.Surjective (LinearMap.snd k M M) ∧
        ¬ ∃ s : M →ₗ[k] M × M, (∀ y, (s y).2 = y) ∧
          ∀ g y, W g (s y) = s (ρ g y) := by sorry

end OMA.S_mo_259096_c2
