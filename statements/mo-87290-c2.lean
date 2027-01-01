-- corrects: mo-87290
import Mathlib

/-!
MathOverflow 87290, Greg Muller, https://mathoverflow.net/questions/87290

Keep the commutative construction and also solve the left ideal question in
"My Motivation". Both constructions are uniform integer polynomials, with
inputs a, b₁, b₂, f₁, g₁, f₂, g₂ in that order. The free algebra additionally
takes the unit relating a and b₂. Only this pair needs to quasi-commute,
so the result covers all pairwise quasi-commuting triples. No centrality
is imposed on the unit. The two input identities express membership of
1 in each left ideal sum, equivalently equality of each sum with R.
-/

namespace OMA.S_mo_87290_c2

theorem main :
    (∃ F G : MvPolynomial (Fin 7) ℤ,
      ∀ (R : Type) [CommRing R] (a b₁ b₂ f₁ g₁ f₂ g₂ : R),
        f₁ * a + g₁ * b₁ = 1 → f₂ * a + g₂ * b₂ = 1 →
        MvPolynomial.aeval ![a, b₁, b₂, f₁, g₁, f₂, g₂] F * a +
          MvPolynomial.aeval ![a, b₁, b₂, f₁, g₁, f₂, g₂] G * (b₁ * b₂) = 1) ∧
    (∃ F G : FreeAlgebra ℤ (Fin 8),
      ∀ (R : Type) [Ring R] (a b₁ b₂ f₁ g₁ f₂ g₂ : R) (u : Rˣ),
        a * b₂ = ↑u * b₂ * a →
        f₁ * a + g₁ * b₁ = 1 → f₂ * a + g₂ * b₂ = 1 →
        let ev := FreeAlgebra.lift ℤ ![a, b₁, b₂, f₁, g₁, f₂, g₂, (↑u : R)]
        ev F * a + ev G * (b₁ * b₂) = 1) := by
  sorry

end OMA.S_mo_87290_c2
