-- corrects: mo-425763
import Mathlib

/-!
Class of finite quotient affine space in Grothendieck ring of varieties, https://mathoverflow.net/questions/425763
Credit: @pankajarm
This is a partial answer, in terms of coordinate rings (Aⁿ // G is the spectrum of the invariant ring of ℂ[x_1, ..., x_n]).
(1) The case n = 1, for every finite group G and every linear action: the invariant ring is a polynomial ring in one
variable, so A¹ // G ≅ A¹ and the two classes agree.
(2) For every n ≥ 2 the equality of classes cannot be proved like this, not even for G of order two: for the action of
{1, -1} by scalars the invariant ring is not isomorphic to a polynomial ring in n variables (it is not factorial), so
Aⁿ // G is not isomorphic to Aⁿ, although by the question the classes agree for abelian G.
The equality of classes for n ≥ 2, in particular for the linear actions of S_n in the edited question, is not covered,
and the Grothendieck ring itself is not formalized.
-/

namespace OMA.S_mo_425763_c2

open MvPolynomial

/-- Substitution `x_i ↦ ∑_j A_{ij} x_j` of a matrix in the coordinate ring of `𝔸ⁿ`. -/
noncomputable def subst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval fun i => ∑ j, C (A i j) * X j

/-- The ring of polynomials invariant under the linear action `ρ` of `G`. -/
noncomputable def invariants {G : Type} [Group G] {n : ℕ} (ρ : G →* GL (Fin n) ℂ) :
    Subalgebra ℂ (MvPolynomial (Fin n) ℂ) :=
  ⨅ g : G, AlgHom.equalizer (subst (ρ g).1) (AlgHom.id ℂ _)

theorem main :
    (∀ (G : Type) [Group G] [Finite G] (ρ : G →* GL (Fin 1) ℂ),
      Nonempty (MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] invariants ρ)) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ ρ : ℤˣ →* GL (Fin n) ℂ, Function.Injective ρ ∧
      (∀ g, (ρ g).1 = ((g : ℤ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      IsEmpty (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] invariants ρ)) := by sorry

end OMA.S_mo_425763_c2
