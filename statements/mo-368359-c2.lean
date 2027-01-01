-- corrects: mo-368359
import Mathlib

/-!
At a nonzero representative x, evaluation at x identifies Hom(Kx,V/Kx)
with V/Kx. A lift x + t v represents the tangent class of v, modulo t².
We work on the entire domain of definition, including rational maps
such as the quadratic Cremona transformation away from its base points.
-/
namespace OMA.S_mo_368359_c2
open MvPolynomial Matrix
variable {K : Type} [Field K]
abbrev V (K : Type) := Fin 3 → K
abbrev Forms (K : Type) [Field K] := Fin 3 → MvPolynomial (Fin 3) K
noncomputable def value (F : Forms K) (x : V K) : V K := fun i => eval x (F i)
noncomputable def jac (F : Forms K) (x : V K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => eval x (pderiv j (F i))
noncomputable def arc (F : Forms K) (x v : V K) (n : ℕ) : V K :=
  fun i => (aeval (fun j => Polynomial.C (x j) + Polynomial.X * Polynomial.C (v j))
    (F i) : Polynomial K).coeff n
abbrev radial (x : V K) := Submodule.span K ({x} : Set (V K))
abbrev Tangent (x : V K) := V K ⧸ radial x

theorem main : ∀ (k : Type) [Field k] (d : ℕ) (F : Forms k),
    (∀ i, (F i).IsHomogeneous d) → ∀ x : V k, x ≠ 0 → value F x ≠ 0 →
    (∀ v, arc F x v 0 = value F x ∧ arc F x v 1 = (jac F x).mulVec v) ∧
    (jac F x).mulVec x = (d : k) • value F x ∧
    ∃ D : Tangent x →ₗ[k] Tangent (value F x),
      (∀ v, D ((radial x).mkQ v) = (radial (value F x)).mkQ (arc F x v 1)) ∧
      ((jac F x).det = 0 ↔ (d : k) = 0 ∨ ¬ Function.Injective D) := by sorry
end OMA.S_mo_368359_c2
