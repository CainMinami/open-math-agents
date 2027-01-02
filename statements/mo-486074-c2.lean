-- corrects: mo-486074
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Nat.Defs

/-!
Sharpness below stabilization for sets, https://mathoverflow.net/questions/486074
Credit: @pankajarm
The earlier statement characterizes symmetric braidings on objects. The question concerns the lifting
properties of forgetful functors. In the post's n = 0 models, the monoid to pointed-set map on morphisms
is injective, and surjective with target the multiplicative naturals exactly for subsingleton sources.
The essential image from commutative monoids is characterized by commutativity and excludes the endomorphisms
of a two-element set. This partial answer checks sharpness at k = 0 and 1, leaving higher categories open.
-/

namespace OMA.S_mo_486074_c2

def forget (M N : Type) [Monoid M] [Monoid N] (f : M →* N) :
    {g : M → N // g 1 = 1} := ⟨f, map_one f⟩

def inImage (M : Type) [Monoid M] : Prop :=
  ∃ (C : Type) (_ : CommMonoid C), Nonempty (C ≃* M)

theorem main :
    (∀ (M N : Type) [Monoid M] [Monoid N], Function.Injective (forget M N)) ∧
    (∀ (M : Type) [Monoid M], Function.Surjective (forget M ℕ) ↔ Subsingleton M) ∧
    (∀ (M : Type) [Monoid M], inImage M ↔ ∀ x y : M, x * y = y * x) ∧
    ¬ inImage (Function.End Bool) := by sorry

end OMA.S_mo_486074_c2
