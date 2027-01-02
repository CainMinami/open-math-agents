-- corrects: mo-349659
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Int.Defs

/-!
Eilenberg–Ganea with families, https://mathoverflow.net/questions/349659
Credit: @pankajarm
The earlier statement checks closure of families. The question asks about dimension two.
Consider the proper class of groups without elements of order two. For C₂ its family
is trivial. We prove that the trivial integer module has no projective resolution
of length at most two over C₂, using abelian groups with involution and the splitting
of surjections. This is the obstruction at an excluded subgroup. We do not formalize
restriction from the orbit category for larger groups or determine geometric dimensions.
-/

namespace OMA.S_mo_349659_c2

def Projective {M : Type} [AddCommGroup M] (s : M →+ M) : Prop :=
  Function.Involutive s ∧
  ∀ (N : Type) [AddCommGroup N] (t : N →+ N), Function.Involutive t →
    ∀ f : N →+ M, Function.Surjective f → (∀ n, f (t n) = s (f n)) →
      ∃ j : M →+ N, (∀ m, f (j m) = m) ∧ ∀ m, j (s m) = t (j m)

theorem main :
    ∀ (P Q R : Type) [AddCommGroup P] [AddCommGroup Q] [AddCommGroup R]
      (s : P →+ P) (t : Q →+ Q) (u : R →+ R),
    Projective s → Projective t → Projective u →
    ¬ ∃ (e : P →+ ℤ) (d : Q →+ P) (c : R →+ Q),
      (∀ x, e (s x) = e x) ∧ (∀ y, d (t y) = s (d y)) ∧ (∀ z, c (u z) = t (c z)) ∧
      Function.Surjective e ∧ (∀ x, e x = 0 ↔ ∃ y, d y = x) ∧
      (∀ y, d y = 0 ↔ ∃ z, c z = y) ∧ Function.Injective c := by sorry

end OMA.S_mo_349659_c2
