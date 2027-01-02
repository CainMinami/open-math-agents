-- corrects: mse-3142145
import Mathlib

/-!
https://math.stackexchange.com/questions/3142145

The adjugate formula gives a polynomial in the source coordinates.
The local inverse rule evaluates it at g y. Even for a polynomial
automorphism with determinant one, evaluating it directly at y can
give the wrong derivative everywhere. This refutes that step of the
proposed integration argument, without deciding the Jacobian conjecture.
-/
namespace OMA.S_mse_3142145_c2

abbrev Space (n : ℕ) := Fin n → ℂ

def PolyMap {n : ℕ} (f : Space n → Space n) : Prop :=
  ∀ i, ∃ p : MvPolynomial (Fin n) ℂ, ∀ x, f x i = p.eval x

noncomputable def J {n : ℕ} (f : Space n → Space n) (x : Space n) :=
  LinearMap.toMatrix' (fderiv ℂ f x).toLinearMap

open Filter Topology

theorem main :
    (∀ (n : ℕ) (f g : Space n → Space n) (c : ℂ), PolyMap f → c ≠ 0 →
      (∀ x, (J f x).det = c) → ∀ y, DifferentiableAt ℂ g y →
      (∀ᶠ z in 𝓝 y, f (g z) = z) →
      J g y = c⁻¹ • (J f (g y)).adjugate) ∧
    (∃ f g : Space 2 → Space 2, PolyMap f ∧ PolyMap g ∧
      Function.LeftInverse g f ∧ Function.RightInverse g f ∧
      (∀ x, (J f x).det = 1) ∧ ∀ y, J g y ≠ (J f y).adjugate) := by
  sorry

end OMA.S_mse_3142145_c2
