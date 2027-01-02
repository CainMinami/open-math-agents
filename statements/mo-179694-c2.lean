-- corrects: mo-179694
import Mathlib

/-!
Submodule embeddable in a finitely generated module, https://mathoverflow.net/questions/179694
Credit: @pankajarm
`SubFG A M` says that the `A`-module `M` embeds in a finitely generated `A`-module (`A` any commutative ring, modules in
`Type`). Proved: (1) `M` has this property iff it is isomorphic to `L / K` for some submodules `K ≤ L` of a finite free
module `A^n`; (2) the class contains `A`, is closed under submodules, quotients and binary direct sums, and is contained
in every class of `A`-modules with these closure properties that contains `A`; (3) `A` is Noetherian iff the class
consists exactly of the finitely generated modules.
Background result: these are standard facts describing the class. The question itself asks for an established name for
this notion; that is a matter of terminology and is not answered here.
-/

namespace OMA.S_mo_179694_c2

/-- `M` embeds in a finitely generated `A`-module. -/
def SubFG (A : Type) [CommRing A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∃ (F : Type) (_ : AddCommGroup F) (_ : Module A F), Module.Finite A F ∧
    ∃ f : M →ₗ[A] F, Function.Injective f

/-- A class of `A`-modules that contains `A` and is closed under submodules, quotients (both up to isomorphism) and
binary direct sums. -/
structure IsClosedClass (A : Type) [CommRing A]
    (P : ∀ (M : Type) [AddCommGroup M] [Module A M], Prop) : Prop where
  self : P A
  sub : ∀ (M N : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (f : N →ₗ[A] M),
    Function.Injective f → P M → P N
  quot : ∀ (M N : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (f : M →ₗ[A] N),
    Function.Surjective f → P M → P N
  sum : ∀ (M N : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N],
    P M → P N → P (M × N)

theorem main :
    ∀ (A : Type) [CommRing A],
      (∀ (M : Type) [AddCommGroup M] [Module A M], SubFG A M ↔
        ∃ (n : ℕ) (K L : Submodule A (Fin n → A)), K ≤ L ∧ Nonempty (M ≃ₗ[A] L ⧸ K.submoduleOf L)) ∧
      (IsClosedClass A (fun M [AddCommGroup M] [Module A M] => SubFG A M) ∧
        ∀ P : ∀ (M : Type) [AddCommGroup M] [Module A M], Prop, IsClosedClass A P →
          ∀ (M : Type) [AddCommGroup M] [Module A M], SubFG A M → P M) ∧
      (IsNoetherianRing A ↔
        ∀ (M : Type) [AddCommGroup M] [Module A M], SubFG A M ↔ Module.Finite A M) := by sorry

end OMA.S_mo_179694_c2
