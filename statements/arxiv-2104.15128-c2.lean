-- corrects: arxiv-2104.15128
import Mathlib

/-!
A Norm Functor for Quadratic Algebras (Owen Biesel), https://arxiv.org/abs/2104.15128
Credit: @pankajarm

The question asks for the relation between discriminant algebras and the norm functor for quadratic algebras.
Let `B` be free over `A` with basis `b`, and let `D` be a quadratic `B`-algebra with basis `1, x`, `x² = T x - N`.
`main` proves (1) the discriminant of `D` over `A` is `disc(b)² · Norm(T² - 4N)`; (2) the algebra `A[√disc(D/A)]` maps
to the norm algebra `Nm(D)` by an `A`-algebra map sending `√disc(D/A)` to `disc(b) (2ω - Norm T)`; and (3) if `2` is
invertible in `A`, this map is an isomorphism exactly when `disc(b)` is a unit, that is, when `B` is étale over `A`.
Modelling: `Nm(D)` is given by the based formula of Section 3 of the paper, and the discriminant algebra is modelled by
`A[√disc]`, which is its usual description only when `2` is invertible.
This is a partial answer: the case where `2` is not invertible and algebras without a basis are not covered.
-/

namespace OMA.S_arxiv_2104_15128_c2

open Polynomial

/-- The polynomial `det(N X + T²)`, with `N` and `T²` acting on `B` by multiplication. -/
noncomputable def normPolynomial {A B ι : Type} [CommRing A] [CommRing B]
    [Algebra A B] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B) (T N : B) : A[X] :=
  (Matrix.of fun i j =>
    X * C (Algebra.leftMulMatrix b N i j) + C (Algebra.leftMulMatrix b (T ^ 2) i j)).det

/-- The constant parameter `n` of the norm algebra `ω² = t ω - n`. -/
noncomputable def normConst {A B ι : Type} [CommRing A] [CommRing B]
    [Algebra A B] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B) (T N : B) : A :=
  (normPolynomial b T N).divX.eval (-4)

/-- The norm of the quadratic `B`-algebra `x² = T x - N`: the `A`-algebra `ω² = Norm(T) ω - n`. -/
abbrev NormAlg {A B ι : Type} [CommRing A] [CommRing B]
    [Algebra A B] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B) (T N : B) : Type :=
  QuadraticAlgebra A (-normConst b T N) (Algebra.norm A T)

/-- The quadratic algebra `A[√d]`. -/
abbrev SqrtAlg {A : Type} [CommRing A] (d : A) : Type := QuadraticAlgebra A d 0

theorem main : ∀ (A B D ι : Type) [CommRing A] [CommRing B] [CommRing D] [Algebra A B] [Algebra B D] [Algebra A D]
    [IsScalarTower A B D] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B) (c : Module.Basis (Fin 2) B D) (T N : B),
    c 0 = 1 → c 1 * c 1 = T • c 1 - N • 1 →
    Algebra.discr A (b.smulTower c) = Algebra.discr A b ^ 2 * Algebra.norm A (T ^ 2 - 4 * N) ∧
    ∃ f : SqrtAlg (Algebra.discr A (b.smulTower c)) →ₐ[A] NormAlg b T N,
      f ⟨0, 1⟩ = Algebra.discr A b • (⟨-Algebra.norm A T, 2⟩ : NormAlg b T N) ∧
      (IsUnit (2 : A) → (Function.Bijective f ↔ IsUnit (Algebra.discr A b))) := by sorry

end OMA.S_arxiv_2104_15128_c2
