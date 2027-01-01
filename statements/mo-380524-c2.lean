-- corrects: mo-380524
import Mathlib

/-!
Classification by the square map on the elementary abelian abelianization.
Write t = 2^(2n). The derived group consists of the central elements
of order dividing two. Its nontriviality and centrality give class two.
The two changes of coordinates below act on elementary abelian groups,
so they are linear over the field of two elements.
-/
namespace OMA.S_mo_380524_c2

def Family (n : ℕ) (G : Type) [Group G] : Prop :=
  0 < n ∧ Finite G ∧ IsPGroup 2 G ∧
  Nat.card G = (2 ^ (2*n)) ^ 3 ∧
  Monoid.exponent G = 4 ∧ Monoid.exponent (Subgroup.center G) = 4 ∧
  Nat.card (Subgroup.center G) = 2 ^ (2*n) ∧
  Nat.card (commutator G) = 2 ^ n ∧
  commutator G ≤ Subgroup.center G ∧ commutator G ≠ ⊥ ∧
  (∀ x : G, x ∈ commutator G ↔ x ∈ Subgroup.center G ∧ x^2 = 1) ∧
  (∀ a : Abelianization G, a^2 = 1) ∧
  ∀ x y : G, orderOf x = 2 → orderOf y = 2 → x*y ≠ y*x →
    ∃ S : Subgroup G, x ∈ S ∧ y ∈ S ∧ Nonempty (S ≃* DihedralGroup 4)

def SquareGraph {G : Type} [Group G] (a : Abelianization G) (d : commutator G) : Prop :=
  ∃ x : G, Abelianization.of x = a ∧ x^2 = (d : G)

theorem main : ∀ (n : ℕ) (G H : Type) [Group G] [Group H],
    Family n G → Family n H →
    (Nat.card (Abelianization G) = 2 ^ (5*n) ∧
     (∀ a : Abelianization G, ∃! d : commutator G, SquareGraph a d) ∧
     (Nonempty (G ≃* H) ↔
       ∃ (u : Abelianization G ≃* Abelianization H) (v : commutator G ≃* commutator H),
         ∀ a d, SquareGraph a d ↔ SquareGraph (u a) (v d))) := by sorry

end OMA.S_mo_380524_c2
