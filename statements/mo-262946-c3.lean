-- corrects: mo-262946-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/262946/base-change-for-the-canonical-derivation-map

In EGA 0_IV (20.5.4.2), for a general commutative square of commutative rings
(A -> B, A -> A', B -> B', A' -> B'), the left vertical arrow is printed as
B' -> Ω_{B/A} ⊗_B B' and called A'-linear, whereas the corrected left arrow is
the A-derivation B -> B' ⊗_B Ω_{B/A} sending b to 1 ⊗ d(b) (with scalars on the
left), the bottom arrow is B -> B', and the top comparison map sends 1 ⊗ d(b)
to d(algebraMap B B' b).

The prior edition mo-262946-c2 only constructs the derivation on B' in the
cocartesian case B' = A' ⊗_A B, omitting general non-cocartesian squares, the
corrected A-derivation on B, and the obstructions to extending to B'. This
edition addresses general squares:
1. The corrected map b ↦ 1 ⊗ d(b) is a unique A-derivation B -> B' ⊗_B Ω_{B/A}
   making the corrected diagram commute with the comparison map.
2. A bare function B' -> B' ⊗_B Ω_{B/A} extending b ↦ 1 ⊗ d(b) exists if and
   only if 1 ⊗ d(b) = 0 for all b in the kernel of B -> B'.
3. An A'-derivation B' -> B' ⊗_B Ω_{B/A} extending b ↦ 1 ⊗ d(b) exists if and
   only if the comparison map has a B'-linear left inverse, and is unique when
   the square is a pushout (extending the pushout construction of mo-262946-c2).
4. For A = A' = ℤ and B = ℤ[X] -> B' = ℤ sending X to 0, no function at all
   satisfies the extension condition.
5. For A = ℤ and A' = B = B' = ℤ[X], no A'-linear map satisfies the extension
   condition.
6. For the diagonal square A = A' = B = ℤ and B' = ℤ × ℤ, an A'-derivation
   extension exists even though the square is not a pushout.
-/
namespace OMA.S_mo_262946_c3

open scoped TensorProduct
open KaehlerDifferential
open Polynomial

section Square

variable (A B A' B' : Type*) [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra A B] [Algebra A A'] [Algebra B B'] [Algebra A' B'] [Algebra A B']
    [IsScalarTower A B B'] [IsScalarTower A A' B']

/-- The canonical arrow at the top of the corrected diagram. -/
noncomputable def comparison : B' ⊗[B] Ω[B⁄A] →ₗ[B'] Ω[B'⁄A'] :=
  (KaehlerDifferential.map A A' B B').liftBaseChange B'

/-- The compatibility required of an extension of the universal derivation. -/
def Extends (f : B' → B' ⊗[B] Ω[B⁄A]) : Prop :=
  ∀ b : B, f (algebraMap B B' b) = (1 : B') ⊗ₜ[B] D A B b

end Square

theorem main :
    (∀ (A B A' B' : Type*) [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
      [Algebra A B] [Algebra A A'] [Algebra B B'] [Algebra A' B'] [Algebra A B']
      [IsScalarTower A B B'] [IsScalarTower A A' B'],
      (∃! d₀ : Derivation A B (B' ⊗[B] Ω[B⁄A]),
        (∀ b : B, d₀ b = (1 : B') ⊗ₜ[B] D A B b) ∧
        (∀ b : B, comparison A B A' B' (d₀ b) = D A' B' (algebraMap B B' b))) ∧
      (∀ (x : B') (b : B), comparison A B A' B' (x ⊗ₜ[B] D A B b) =
        x • D A' B' (algebraMap B B' b)) ∧
      ((∃ f : B' → B' ⊗[B] Ω[B⁄A], Extends A B B' f) ↔
        ∀ b : B, algebraMap B B' b = 0 → (1 : B') ⊗ₜ[B] D A B b = 0) ∧
      ((∃ d : Derivation A' B' (B' ⊗[B] Ω[B⁄A]), Extends A B B' d) ↔
        ∃ r : Ω[B'⁄A'] →ₗ[B'] B' ⊗[B] Ω[B⁄A],
          r.comp (comparison A B A' B') = LinearMap.id) ∧
      (Algebra.IsPushout A A' B B' →
        ∃! d : Derivation A' B' (B' ⊗[B] Ω[B⁄A]), Extends A B B' d)) ∧
    (letI : Algebra ℤ[X] ℤ := (evalRingHom (0 : ℤ)).toAlgebra
     IsScalarTower ℤ ℤ[X] ℤ ∧
       ¬ ∃ f : ℤ → ℤ ⊗[ℤ[X]] Ω[ℤ[X]⁄ℤ], Extends ℤ ℤ[X] ℤ f) ∧
    (¬ ∃ f : ℤ[X] →ₗ[ℤ[X]] ℤ[X] ⊗[ℤ[X]] Ω[ℤ[X]⁄ℤ], Extends ℤ ℤ[X] ℤ[X] f) ∧
    (¬ Algebra.IsPushout ℤ ℤ ℤ (ℤ × ℤ)) ∧
    (∃ d : Derivation ℤ (ℤ × ℤ) ((ℤ × ℤ) ⊗[ℤ] Ω[ℤ⁄ℤ]), Extends ℤ ℤ (ℤ × ℤ) d) := by
  sorry

end OMA.S_mo_262946_c3
