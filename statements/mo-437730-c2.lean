-- corrects: mo-437730
import Mathlib

namespace OMA.S_mo_437730_c2

/-!
https://mathoverflow.net/questions/437730

We use the joint Newton polytope convention, taking the convex hull of
all monomial exponents occurring in any member of the family. The empty
support gives the empty hull. For an infinite family we take the closed
convex hull, which need not be bounded. The two metric tests below describe
the lower and upper Kuratowski limits, respectively.
-/

variable {d : ℕ} {K : Type} [CommSemiring K]

def exponents (S : Set (MvPolynomial (Fin d) K)) : Set (Fin d → ℝ) :=
  {x | ∃ p ∈ S, ∃ a ∈ p.support, x = fun j => (a j : ℝ)}

noncomputable def newton (S : Finset (MvPolynomial (Fin d) K)) : Set (Fin d → ℝ) :=
  convexHull ℝ (exponents (S : Set (MvPolynomial (Fin d) K)))

noncomputable def limitBody (A : ℕ → Finset (MvPolynomial (Fin d) K)) :
    Set (Fin d → ℝ) :=
  closure (convexHull ℝ (exponents (⋃ i, (A i : Set (MvPolynomial (Fin d) K)))))

open Filter in
theorem main : ∀ (d : ℕ) (K : Type) [CommSemiring K]
    (A : ℕ → Finset (MvPolynomial (Fin d) K)), Monotone A →
    IsClosed (limitBody A) ∧ Convex ℝ (limitBody A) ∧
    limitBody A = closure (⋃ i, newton (A i)) ∧
    (∀ x, (x ∈ limitBody A ↔ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, ∃ y ∈ newton (A i), dist x y < ε) ∧
      (x ∈ limitBody A ↔ ∀ ε : ℝ, 0 < ε →
      ∃ᶠ i in atTop, ∃ y ∈ newton (A i), dist x y < ε)) ∧
    (Bornology.IsBounded (limitBody A) ↔
      (exponents (⋃ i, (A i : Set (MvPolynomial (Fin d) K)))).Finite) ∧
    (Bornology.IsBounded (limitBody A) ↔
      ∃ N, ∀ i ≥ N, newton (A i) = limitBody A) := by sorry

end OMA.S_mo_437730_c2
