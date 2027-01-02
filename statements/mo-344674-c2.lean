-- corrects: mo-344674
import Mathlib

/-!
Iterated characterization pushing, https://mathoverflow.net/questions/344674
Credit: @pankajarm
The first two "pushes" described in the question, proved for Lean's types.
(1) For a type `N` with a map `S` and a point `z`: `(N, S, z)` is initial among pointed types with a self-map iff
`S` is injective, `S n ≠ z` for all `n`, and induction holds (the second-order Peano axioms).
(2) The category `Type` of small types is the free category with small coproducts on one object: for every category `C`
with small coproducts (objects in `Type 1`, morphisms in `Type`) and every object `c`, some coproduct preserving functor
`F : Type ⥤ C` sends the one-point type to a copy of `c`, and for two coproduct preserving functors every isomorphism
between their values at the one-point type extends to a unique natural isomorphism.
Background result: both facts are standard, and the asker suggests them. This is a partial answer: whether formal
systems built on the full infinite tower, or on `(∞,n)`-categories, exist is not covered.
-/

namespace OMA.S_mo_344674_c2

open CategoryTheory CategoryTheory.Limits

/-- `(N, S, z)` is initial among pointed types with a self-map. -/
def IsInitialNat (N : Type) (S : N → N) (z : N) : Prop :=
  ∀ (X : Type) (f : X → X) (x : X), ∃! h : N → X, h z = x ∧ ∀ n, h (S n) = f (h n)

/-- The second-order Peano axioms. -/
def Peano (N : Type) (S : N → N) (z : N) : Prop :=
  Function.Injective S ∧ (∀ n, S n ≠ z) ∧ ∀ P : N → Prop, P z → (∀ n, P n → P (S n)) → ∀ n, P n

/-- The functor preserves all small coproducts. -/
def PreservesCoprod {C : Type 1} [Category.{0} C] (F : Type ⥤ C) : Prop :=
  ∀ J : Type, PreservesColimitsOfShape (Discrete J) F

theorem main :
    (∀ (N : Type) (S : N → N) (z : N), IsInitialNat N S z ↔ Peano N S z) ∧
    (∀ (C : Type 1) [Category.{0} C] [HasCoproducts.{0} C],
      (∀ c : C, ∃ F : Type ⥤ C, PreservesCoprod F ∧ Nonempty (F.obj PUnit ≅ c)) ∧
      (∀ F G : Type ⥤ C, PreservesCoprod F → PreservesCoprod G → ∀ e : F.obj PUnit ≅ G.obj PUnit,
        ∃! α : F ≅ G, α.app PUnit = e)) := by sorry

end OMA.S_mo_344674_c2
