-- corrects: mo-295150
import Mathlib

/-!
MathOverflow 295150. A Lie algebra over invariant functions, acting by derivations,
with finite-dimensional real Lie algebras on the orbits.

Use the function-algebra formulation. A is the algebra of smooth real functions
on the manifold, B any algebra of common first integrals containing the structure
coefficients. Vector fields killing B are precisely B-linear derivations (B is
an ℝ-algebra). The theorem works for arbitrary such algebras.
On an orbit take C to be the image of restriction of A, π the restriction,
and χ evaluation of invariants at any point of the orbit. Tangency says
that functions vanishing there still vanish there after differentiation.
The result uses actual operators, so relations among generators are allowed
and the orbit Lie algebras need not have constant dimension or isomorphism type.
-/

namespace OMA.S_mo_295150_c2

theorem main : ∀ (B A : Type) [CommRing B] [Algebra ℝ B] [CommRing A] [Algebra ℝ A]
    [Algebra B A] [IsScalarTower ℝ B A] (n : ℕ)
    (X : Fin n → Derivation B A A) (c : Fin n → Fin n → Fin n → B)
    (br : ∀ i j f, X i (X j f) - X j (X i f) = ∑ k, c i j k • X k f),
    letI : LieRing (Module.End B A) := LieRing.ofAssociativeRing
    (∃ L : LieSubalgebra B (Module.End B A),
      L.toSubmodule = Submodule.span B (Set.range fun i => (X i).toLinearMap) ∧
      L.toSubmodule.FG) ∧
    ∀ (C : Type) [CommRing C] [Algebra ℝ C] (π : A →ₐ[ℝ] C)
      (χ : B →ₐ[ℝ] ℝ), Function.Surjective π →
      (∀ b f, π (b • f) = χ b • π f) →
      (∀ i f, π f = 0 → π (X i f) = 0) →
      letI : LieRing (Module.End ℝ C) := LieRing.ofAssociativeRing
      ∃ (Y : Fin n → Module.End ℝ C) (L : LieSubalgebra ℝ (Module.End ℝ C)),
        (∀ i f, Y i (π f) = π (X i f)) ∧
        (∀ i j, ⁅Y i, Y j⁆ = ∑ k, χ (c i j k) • Y k) ∧
        L.toSubmodule = Submodule.span ℝ (Set.range Y) ∧
        FiniteDimensional ℝ L ∧ Module.finrank ℝ L ≤ n := by sorry

end OMA.S_mo_295150_c2
