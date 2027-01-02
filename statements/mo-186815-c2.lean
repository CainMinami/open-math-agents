-- corrects: mo-186815
import Mathlib

/-!
MathOverflow 186815, the case U = ℂ. We use the compact-open topology on
entire maps of a complex unital Banach algebra into itself. The calculus
has closed image in this space and is dense precisely for scalar algebras.
-/
namespace OMA.S_mo_186815_c2

noncomputable def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

noncomputable def entireCalc {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    (f : ℂ → ℂ) (x : A) : A := ∑' n, coeff f n • x ^ n

def Approximable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (F : A → A) : Prop :=
  ∀ K : Set A, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ x ∈ K, ‖F x - entireCalc f x‖ < ε

theorem main : ∀ (A : Type) [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [Nontrivial A],
    (∀ f : ℂ → ℂ, Differentiable ℂ f → Differentiable ℂ (entireCalc (A := A) f)) ∧
    (∀ F : A → A, Differentiable ℂ F →
      (Approximable F ↔ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ F = entireCalc f)) ∧
    ((∀ F : A → A, Differentiable ℂ F → Approximable F) ↔
      Function.Surjective (algebraMap ℂ A)) := by sorry

end OMA.S_mo_186815_c2
