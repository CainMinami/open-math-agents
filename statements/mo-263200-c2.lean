-- corrects: mo-263200
import Mathlib

/-!
# Theta characteristics as unordered pairs
https://mathoverflow.net/questions/263200

We ask for a canonical identification in the symplectic model of the question.
A characteristic records the values of a quadratic refinement on a symplectic
basis. Its Arf invariant is the dot product of the two rows. Naturality means
that every symplectic change of coordinates acts on the ground set and the
identification intertwines pullback of refinements with transport of pairs.
We allow arbitrary permutations of the ground set, labelled by Fin only for
convenience. The ground set action is contravariant, as is pullback.
This concerns the intrinsic symplectic data, leaving constructions using
additional geometric choices outside its scope.
-/

namespace OMA.S_mo_263200_c2

abbrev V (g : ℕ) := (Fin g → ZMod 2) × (Fin g → ZMod 2)

def arf {g : ℕ} (c : V g) : ZMod 2 := ∑ i, c.1 i * c.2 i

def pairing {g : ℕ} (x y : V g) : ZMod 2 :=
  ∑ i, (x.1 i * y.2 i + x.2 i * y.1 i)

def refinement {g : ℕ} (c x : V g) : ZMod 2 :=
  arf x + ∑ i, (c.1 i * x.1 i + c.2 i * x.2 i)

abbrev Spin (g : ℕ) (b : ZMod 2) := {c : V g // arf c = b}
abbrev Pairs (n : ℕ) := {s : Finset (Fin n) // s.card = 2}

abbrev Change (g : ℕ) := V g ≃ₗ[ZMod 2] V g

def Symplectic {g : ℕ} (T : Change g) : Prop :=
  ∀ x y, pairing (T x) (T y) = pairing x y

def Canonical (g : ℕ) (b : ZMod 2) (n : ℕ) : Prop :=
  ∃ (e : Spin g b ≃ Pairs n) (act : Change g → Equiv.Perm (Fin n)),
    (∀ i, act (LinearEquiv.refl _ _) i = i) ∧
    (∀ T U, Symplectic T → Symplectic U →
      ∀ i, act (T.trans U) i = act T (act U i)) ∧
    ∀ T, Symplectic T → ∀ c d : Spin g b,
      (∀ x, refinement d.val x = refinement c.val (T x)) →
      (e d).val = (e c).val.map (act T).toEmbedding

theorem main : (∀ g : ℕ, Canonical g 0 (2^g + 1)) ∨
    (∀ g : ℕ, Canonical g 1 (2^g)) := by sorry

end OMA.S_mo_263200_c2
