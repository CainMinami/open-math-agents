-- corrects: mo-159209
import Mathlib

/-!
# A nonzero example over an indecomposable semiring

https://mathoverflow.net/questions/159209

Work in semimodules over a commutative semiring R. This is a cocomplete
symmetric monoidal category with the usual tensor–Hom adjunction, so
tensoring preserves coequalizers. A one-term dual basis (u,f) exhibits
duality with the linear dual. Coevaluation sends 1 to f ⊗ u and the
second triangle follows by applying any functional to the first.
The rank-one operator identification gives the endomorphism algebra
(up to taking the opposite according to the multiplication convention).

We state the stronger obstruction that even the ordinary tensor of
an arbitrary R-semimodule N with any compatible left End(X)-semimodule M
cannot surject linearly onto R. Indeed a Morita inverse pair would give
such a surjection by composing the quotient N ⊗ M → N ⊗[End(X)] M
with the bimodule isomorphism to R. Passing to the opposite algebra just
swaps the two sides by symmetry.

The last conjunct rules out any decomposition of ℕ∞ into two nonzero
semiring factors, since their coordinate units would be orthogonal
and sum to one.
-/

namespace OMA.S_mo_159209_c2

open scoped TensorProduct

def fixedPart {R : Type} [CommSemiring R] (e : R) : Submodule R R where
  carrier := {x | e * x = x}
  zero_mem' := mul_zero e
  add_mem' := by
    intro x y hx hy
    change e * x = x at hx
    change e * y = y at hy
    change e * (x + y) = x + y
    rw [mul_add, hx, hy]
  smul_mem' := by
    intro r x hx
    change e * x = x at hx
    change e * (r * x) = r * x
    rw [mul_left_comm, hx]

def ExampleOver (R : Type) [CommSemiring R] (X : Type) [AddCommMonoid X]
    [Module R X] : Prop :=
  Nontrivial X ∧
  (∃ (u : X) (f : X →ₗ[R] R), ∀ x : X, f x • u = x) ∧
  ∀ (N M : Type) [AddCommMonoid N] [Module R N]
    [AddCommMonoid M] [Module R M] [Module (Module.End R X) M]
    [IsScalarTower R (Module.End R X) M]
    (p : N ⊗[R] M →ₗ[R] R), ¬ Function.Surjective p

theorem main :
    (∀ (R : Type) [CommSemiring R] (e : R), e * e = e → e ≠ 0 → e ≠ 1 →
      ExampleOver R (fixedPart e)) ∧
    ExampleOver ℕ∞ (fixedPart (⊤ : ℕ∞)) ∧
    (∀ a b : ℕ∞, a + b = 1 → a * b = 0 → a = 0 ∨ b = 0) := by
  sorry

end OMA.S_mo_159209_c2
