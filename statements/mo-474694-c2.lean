-- corrects: mo-474694
import Mathlib

/-!
MathOverflow 474694, Griess Lemma 2.9.
The natural module is the defining quadratic space V pulled back along the
vector representation of Spin into SO. The Clifford identity specifies the
action without choosing coordinates. No surjectivity on K-points is assumed.
-/
namespace OMA.S_mo_474694_c2

theorem main :
    ∀ (K : Type) [Field K] [Invertible (2 : K)]
      (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (Q : QuadraticForm K V), Q.polarBilin.Nondegenerate →
    ∃ ρ : spinGroup Q →* Module.End K V,
      (∀ (g : spinGroup Q) (v : V), CliffordAlgebra.ι Q (ρ g v) =
        (g : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * (↑(g⁻¹) : CliffordAlgebra Q)) ∧
      (∀ g v, Q (ρ g v) = Q v) ∧
      (∀ g, (ρ g).det = 1) ∧
      (∀ g, ρ (g ^ 2) = -1 → Even (Module.finrank K V)) ∧
      (∀ g, ρ (g ^ 2) = -1 → ∀ (a : K) (x : V), x ≠ 0 → ρ g x = a • x →
        a ^ 2 = -1 ∧ ∃ y : V, ρ g y = (-a) • y ∧ Q.polarBilin x y ≠ 0) := by
  sorry

end OMA.S_mo_474694_c2
