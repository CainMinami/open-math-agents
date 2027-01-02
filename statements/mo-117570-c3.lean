-- corrects: mo-117570-c2
import Mathlib

/-!
# Binary operations on tripotents

Source: https://mathoverflow.net/questions/117570

Ring multiplication gives a semigroup law on tripotents and is preserved by every unital
ring homomorphism. Preservation by all such homomorphisms is equivalent to evaluation
by one integer polynomial.

The group obstruction in mo-117570-c2 concerns polynomial laws. Here it holds even when
the family of laws is only required to be preserved by ring isomorphisms. In the ring
of integer pairs congruent modulo two, the coordinate swap fixes three tripotents and
moves two. A group law on these tripotents cannot be preserved by that swap. If no
compatibility is required, each tripotent set admits a group law.
-/

namespace OMA.S_mo_117570_c3

universe u

/-- The tripotents of a ring. -/
def T (R : Type u) [CommRing R] := {x : R // x ^ 3 = x}

/-- The map on tripotents induced by a unital ring homomorphism. -/
def map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (x : T R) : T S :=
  ⟨f x.val, by rw [← map_pow, x.property]⟩

/-- Ring multiplication on tripotents. -/
def product (R : Type u) [CommRing R] [Nontrivial R] (x y : T R) : T R :=
  ⟨x.val * y.val, by rw [mul_pow, x.property, y.property]⟩

/-- A binary operation on tripotents in each nonzero commutative ring. -/
abbrev LawFamily :=
  ∀ (R : Type u) [CommRing R] [Nontrivial R], T R → T R → T R

/-- Naturality means preservation by every unital ring homomorphism. -/
def IsNatural (op : LawFamily.{u}) : Prop :=
  ∀ (R S : Type u) [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S]
    (f : R →+* S) (x y : T R), map f (op R x y) = op S (map f x) (map f y)

/-- Every ring isomorphism preserves the chosen operations. -/
def IsIsoInvariant (op : LawFamily.{u}) : Prop :=
  ∀ (R S : Type u) [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S]
    (e : R ≃+* S) (x y : T R),
      map e.toRingHom (op R x y) = op S (map e.toRingHom x) (map e.toRingHom y)

/-- One integer polynomial evaluates to the given operation in every ring. -/
def IsPolynomial (op : LawFamily.{u}) : Prop :=
  ∃ p : MvPolynomial (Fin 2) ℤ,
    ∀ (R : Type u) [CommRing R] [Nontrivial R] (x y : T R),
      (op R x y).val = MvPolynomial.aeval ![x.val, y.val] p

/-- Each operation in the family is the multiplication of a group. -/
def GivesGroups (op : LawFamily.{u}) : Prop :=
  ∀ (R : Type u) [CommRing R] [Nontrivial R],
    ∃ g : Group (T R), ∀ x y, g.mul x y = op R x y

theorem main :
    (IsNatural (fun R _ _ => product R) ∧
      ∀ (R : Type u) [CommRing R] [Nontrivial R] (x y z : T R),
        product R (product R x y) z = product R x (product R y z)) ∧
    (∀ op : LawFamily.{u}, IsNatural op ↔ IsPolynomial op) ∧
    (¬ ∃ op : LawFamily.{u}, IsIsoInvariant op ∧ GivesGroups op) ∧
    (∀ (R : Type u) [CommRing R] [Nontrivial R], Nonempty (Group (T R))) := by
  sorry

end OMA.S_mo_117570_c3
