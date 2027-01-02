-- corrects: mo-273748
import Mathlib

/-!
MathOverflow 273748. Count middle groups up to abstract isomorphism.
The finite formula enumerates normalized multiplication tables, keeping one
distinct orbit per group. For the two cyclic factors on each side take
N and A to be products of Multiplicative (ZMod k) for positive moduli.
-/
namespace OMA.S_mo_273748_c2

structure Extension (N A : Type) [CommGroup N] [CommGroup A] where
  G : Type
  [grp : Group G]
  i : N →* G
  p : G →* A
  inj : Function.Injective i
  surj : Function.Surjective p
  exactness : ∀ g, p g = 1 ↔ ∃ n, i n = g

instance {N A : Type} [CommGroup N] [CommGroup A] (E : Extension N A) : Group E.G := E.grp

variable (N A : Type) [CommGroup N] [CommGroup A]

def sameGroup : Setoid (Extension N A) where
  r E F := Nonempty (E.G ≃* F.G)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev Table (X : Type) := X → X → X

def valid (t : Table (N × A)) : Prop :=
  (∀ x y z, t (t x y) z = t x (t y z)) ∧
  (∀ x, t 1 x = x) ∧ (∀ x, t x 1 = x) ∧
  (∀ x, ∃ y, t y x = 1) ∧
  (∀ n m : N, t (n, 1) (m, 1) = (n * m, 1)) ∧
  (∀ x y, (t x y).2 = x.2 * y.2)


open Classical in
noncomputable def orbitTables {X : Type} [Fintype X] (t : Table X) : Finset (Table X) :=
  Finset.univ.image fun e : Equiv.Perm X => fun x y => e.symm (t (e x) (e y))

open Classical in
noncomputable def count [Fintype N] [Fintype A] : ℕ :=
  ((Finset.univ.filter (valid N A)).image orbitTables).card

theorem main : ∀ (N A : Type) [CommGroup N] [CommGroup A] [Fintype N] [Fintype A],
    Finite (Quotient (sameGroup N A)) ∧ Nat.card (Quotient (sameGroup N A)) = count N A := by
  sorry

end OMA.S_mo_273748_c2
