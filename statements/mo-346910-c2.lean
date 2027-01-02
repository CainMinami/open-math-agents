-- corrects: mo-346910
import Mathlib

/-!
MathOverflow 346910. A sufficient condition in the affine case is that
the finite group acts by translations from the torus. We work contravariantly
over ℂ. The coordinate ring of a normal affine toric variety is the Laurent
subalgebra supported on lattice points of a rational polyhedral cone.
The rows of D give its integral inequalities. The quotient Spec(A^G) has
the same description with the same inequalities on a sublattice containing
|G| times the original lattice, hence of finite index.
-/
namespace OMA.S_mo_346910_c2

abbrev Lattice (n : ℕ) := Fin n → ℤ

def coneRingPresentation {n r : ℕ} (D : Fin r → (Lattice n →+ ℤ))
    (K : AddSubgroup (Lattice n)) {A : Type} [CommRing A] [Algebra ℂ A]
    (j : A →ₐ[ℂ] AddMonoidAlgebra ℂ (Lattice n)) : Prop :=
  Function.Injective j ∧ ∀ p, p ∈ Set.range j ↔
    ∀ m, p.coeff m ≠ 0 → m ∈ K ∧ ∀ i, 0 ≤ D i m

def fixedRing {G A : Type} [Group G] [CommRing A] [Algebra ℂ A]
    (ρ : G →* (A ≃ₐ[ℂ] A)) : Subalgebra ℂ A where
  carrier := {a | ∀ g, ρ g a = a}
  mul_mem' := by intro a b ha hb g; rw [map_mul, ha g, hb g]
  add_mem' := by intro a b ha hb g; rw [map_add, ha g, hb g]
  algebraMap_mem' := by intro c g; exact (ρ g).commutes c

theorem main : ∀ (n r : ℕ) (D : Fin r → (Lattice n →+ ℤ))
    (A : Type) [CommRing A] [Algebra ℂ A]
    (j : A →ₐ[ℂ] AddMonoidAlgebra ℂ (Lattice n)),
    coneRingPresentation D ⊤ j →
    ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (A ≃ₐ[ℂ] A))
      (χ : G →* (Multiplicative (Lattice n) →* ℂˣ)),
    (∀ g a m, (j (ρ g a)).coeff m =
      (χ g (Multiplicative.ofAdd m) : ℂ) * (j a).coeff m) →
    ∃ K : AddSubgroup (Lattice n), (∀ m : Lattice n, Fintype.card G • m ∈ K) ∧
      coneRingPresentation D K (j.comp (fixedRing ρ).val) := by sorry

end OMA.S_mo_346910_c2
