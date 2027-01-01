-- corrects: mo-462715
import Mathlib

/-!
MathOverflow 462715, Antoine.  The degree-two argument follows Dave Benson's comment.
We use inhomogeneous group cochains with trivial coefficients. For odd p the
exterior summand can be represented by alternating bilinear forms (antisymmetrize
cup products and divide by two). The coordinate Bocksteins are the carries
in adding least nonnegative representatives modulo p.
-/

namespace OMA.S_mo_462715_c2

abbrev V (p n : ℕ) := Fin n → ZMod p

variable {p n : ℕ} [Fact p.Prime]

def Z2 (p n : ℕ) := {f : V p n → V p n → ZMod p //
  ∀ x y z, f x y + f (x + y) z = f y z + f x (y + z)}

def cohomologous (p n : ℕ) : Setoid (Z2 p n) where
  r f g := ∃ b : V p n → ZMod p, ∀ x y,
    f.val x y = g.val x y + (b x + b y - b (x + y))
  iseqv := by
    constructor
    · intro f
      exact ⟨fun _ => 0, by intros; simp⟩
    · rintro f g ⟨b, hb⟩
      exact ⟨fun x => -b x, by intro x y; rw [hb]; dsimp only; ring⟩
    · rintro f g h ⟨b, hb⟩ ⟨c, hc⟩
      exact ⟨fun x => b x + c x, by intro x y; rw [hb, hc]; dsimp only; ring⟩

abbrev H2 (p n : ℕ) := Quotient (cohomologous p n)

def cls (f : Z2 p n) : H2 p n := Quotient.mk _ f

def zeroClass (p n : ℕ) : H2 p n :=
  cls ⟨fun _ _ => 0, by intros; simp⟩

def carry (u v : ZMod p) : ZMod p :=
  if p ≤ u.val + v.val then 1 else 0

/-- Only the spanning assertion in degree two of the known cohomology ring is needed. -/
def degreeTwoSpanned (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ c : H2 p n, ∃ (A : V p n →ₗ[ZMod p] V p n →ₗ[ZMod p] ZMod p)
    (a : Fin n → ZMod p) (f : Z2 p n),
    (∀ x y, A x y = -A y x) ∧
    (∀ x y, f.val x y = A x y + ∑ j, a j * carry (x j) (y j)) ∧ cls f = c

/-- Vanishing of the extension class using the exterior and Bockstein summands. -/
theorem main : ∀ (p n : ℕ) [Fact p.Prime], Odd p → degreeTwoSpanned p n →
    ∀ {E : Type} [AddCommGroup E] (i : ZMod p →+ E) (π : E →+ V p n),
      Function.Injective i → i.range = π.ker → (∀ g : E, p • g = 0) →
      ∀ (s : V p n → E) (γ : Z2 p n), (∀ x, π (s x) = x) →
        (∀ x y, i (γ.val x y) = s x + s y - s (x + y)) →
        cls γ = zeroClass p n := by sorry

end OMA.S_mo_462715_c2
