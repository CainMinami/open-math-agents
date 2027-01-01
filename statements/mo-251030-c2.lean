-- corrects: mo-251030
import Mathlib

/-!
The bilinear Aronszajn–Gagliardo realization question, in the exact
(isometric) sense of https://mathoverflow.net/questions/251030.

We give a negative answer already on the full subcategory of real Banach
couples with both endpoints carried by the same finite-dimensional space.
Here every norm is complete and intermediate, and the functor acts on maps
by restriction, hence by the original maps. Any realization on all couples
would restrict to one here. The prescribed norm must itself interpolate
ALL linear and bilinear endomorphisms with constant one.
-/

namespace OMA.S_mo_251030_c2

def IsNormOn (E : Type) [AddCommGroup E] [Module ℝ E] (p : E → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∀ x, p x = 0 ↔ x = 0) ∧
  (∀ x y, p (x + y) ≤ p x + p y) ∧ (∀ (r : ℝ) x, p (r • x) = |r| * p x)

structure Couple where
  E : Type
  [group : AddCommGroup E]
  [module : Module ℝ E]
  [finite : FiniteDimensional ℝ E]
  p : E → ℝ
  q : E → ℝ
  hp : IsNormOn E p
  hq : IsNormOn E q

instance (A : Couple) : AddCommGroup A.E := A.group
instance (A : Couple) : Module ℝ A.E := A.module
instance (A : Couple) : FiniteDimensional ℝ A.E := A.finite

def LinearExact (A B : Couple) (a : A.E → ℝ) (b : B.E → ℝ) : Prop :=
  ∀ (T : A.E →ₗ[ℝ] B.E) (c : ℝ), 0 ≤ c →
    (∀ x, B.p (T x) ≤ c * A.p x) →
    (∀ x, B.q (T x) ≤ c * A.q x) →
    ∀ x, b (T x) ≤ c * a x

def BilinearExact (A B D : Couple) (a : A.E → ℝ) (b : B.E → ℝ) (d : D.E → ℝ) : Prop :=
  ∀ (T : A.E →ₗ[ℝ] B.E →ₗ[ℝ] D.E) (c : ℝ), 0 ≤ c →
    (∀ x y, D.p (T x y) ≤ c * A.p x * B.p y) →
    (∀ x y, D.q (T x y) ≤ c * A.q x * B.q y) →
    ∀ x y, d (T x y) ≤ c * a x * b y

def ExactFunctor (F : (A : Couple) → A.E → ℝ) : Prop :=
  (∀ A, IsNormOn A.E (F A)) ∧
  (∀ A B, LinearExact A B (F A) (F B)) ∧
  (∀ A B D, BilinearExact A B D (F A) (F B) (F D))

theorem main : ∃ (A : Couple) (a : A.E → ℝ),
    IsNormOn A.E a ∧ LinearExact A A a a ∧ BilinearExact A A A a a a ∧
    ¬ ∃ F, ExactFunctor F ∧ F A = a := by sorry

end OMA.S_mo_251030_c2
