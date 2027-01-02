-- corrects: mo-89101
import Mathlib

/-!
# The one-sided bar resolution for a connected graded algebra
https://mathoverflow.net/questions/89101

For a left ideal I put M = R/I. Stage n stores the target of the nth map,
starting with M. Its source is R ⊗[k] (… (R ⊗[k] M)), with n+1 copies of R.
Writing s(x) = 1 ⊗ x, the recursion is
  d₀(r ⊗ m) = r • m,  dₙ₊₁(r ⊗ x) = r • x - r • s(dₙ x).
Expanding gives the alternating adjacent products and final module action.
This is the unnormalized bar complex. No homogeneity of I is required.
-/

namespace OMA.S_mo_89101_c2
noncomputable section
open scoped TensorProduct

variable (k R : Type) [Field k] [Ring R] [Algebra k R]

structure Stage where
  V : Type
  [add : AddCommGroup V]
  [vec : Module k V]
  [act : Module R V]
  [tower : IsScalarTower k R V]
  p : V →ₗ[k] V


variable {k R}

instance (T : Stage k R) : AddCommGroup T.V := T.add
instance (T : Stage k R) : Module k T.V := T.vec
instance (T : Stage k R) : Module R T.V := T.act
instance (T : Stage k R) : IsScalarTower k R T.V := T.tower

/-- Extend the value on 1 ⊗ x by left R-linearity. -/
def barMap (T : Stage k R) : R ⊗[k] T.V →ₗ[R] T.V :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton R _ T.p)

def insertOne (T : Stage k R) : T.V →ₗ[k] R ⊗[k] T.V :=
  TensorProduct.mk k R T.V 1

abbrev step (T : Stage k R) : Stage k R where
  V := R ⊗[k] T.V
  p := LinearMap.id - (insertOne T).comp ((barMap T).restrictScalars k)

variable (k) (I : Submodule R R)

def stage : ℕ → Stage k R
  | 0 => { V := R ⧸ I, p := LinearMap.id }
  | n + 1 => step (stage n)

theorem main : ∀ (K A : Type) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
    (G : ℕ → Submodule K A) [GradedAlgebra G],
    G 0 = (⊥ : Subalgebra K A).toSubmodule →
    Algebra.adjoin K (G 1 : Set A) = ⊤ →
    ∀ J : Submodule A A,
      (∀ n, Module.Free A (A ⊗[K] (stage K J n).V)) ∧
      Function.Surjective (barMap (stage K J 0)) ∧
      (∀ n, (barMap (step (stage K J n))).range = (barMap (stage K J n)).ker) := by sorry

end
end OMA.S_mo_89101_c2
