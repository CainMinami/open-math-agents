-- corrects: arxiv-1910.09751
import Mathlib

/-!
# A tractable invariant of Z-linear quasigroups that the ordinary character misses

Source: https://arxiv.org/abs/1910.09751
Credit: @pankajarm; the question and the phenomenon (Z-linear quasigroups with equal character that
are not isomorphic) are due to Jonathan D. H. Smith and Stefanie G. Wang.

A linear quasigroup is modelled as its pair of automorphisms `(ρ, λ)` of a module. We prove: for
every integer `m`, the property "the image of `ρ - 1` lies in `m A`" is a Z-isomorphism invariant
(checkable on a matrix by reducing its entries mod `m`). For `ρ_c(x, y) = (x + c y, y)`, `λ = 1` on
`Z^2`, the quasigroups with `c = 2` and `c = 1` are separated by this invariant, hence not isomorphic
over Z, while their rational versions are isomorphic over Q (so the ordinary characters agree).
This is a partial answer: a complete tractable invariant over Z is not covered.
-/

namespace OMA.S_arxiv_1910_09751_c2

/-- An `S`-linear quasigroup `x · y = ρ x + λ y`, recorded by its two automorphisms. -/
structure Pique (S A : Type) [CommRing S] [AddCommGroup A] [Module S A] where
  right : A ≃ₗ[S] A
  left : A ≃ₗ[S] A

/-- Linear isomorphism of linear quasigroups. -/
def Isomorphic {S A B : Type} [CommRing S] [AddCommGroup A] [Module S A] [AddCommGroup B]
    [Module S B] (P : Pique S A) (Q : Pique S B) : Prop :=
  ∃ e : A ≃ₗ[S] B, (∀ a, e (P.right a) = Q.right (e a)) ∧ (∀ a, e (P.left a) = Q.left (e a))

/-- The shear `(x, y) ↦ (x + c y, y)` on `R^2`. -/
def shear (R : Type) [CommRing R] (c : R) : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) where
  toFun v := ![v 0 + c * v 1, v 1]
  invFun v := ![v 0 - c * v 1, v 1]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- The linear quasigroup on `R^2` with `ρ = shear c` and `λ = 1`. -/
def unip (R : Type) [CommRing R] (c : R) : Pique R (Fin 2 → R) :=
  ⟨shear R c, LinearEquiv.refl R _⟩

/-- The image of `ρ - 1` is contained in `m A`. -/
def RightDivBy {A : Type} [AddCommGroup A] [Module ℤ A] (P : Pique ℤ A) (m : ℤ) : Prop :=
  ∀ x : A, ∃ y : A, P.right x - x = m • y

theorem main :
    (∀ (A B : Type) [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
      (P : Pique ℤ A) (Q : Pique ℤ B) (m : ℤ), Isomorphic P Q → (RightDivBy P m ↔ RightDivBy Q m)) ∧
    RightDivBy (unip ℤ 2) 2 ∧ ¬ RightDivBy (unip ℤ 1) 2 ∧
    ¬ Isomorphic (unip ℤ 2) (unip ℤ 1) ∧
    Isomorphic (unip ℚ 2) (unip ℚ 1) := by
  sorry

end OMA.S_arxiv_1910_09751_c2
