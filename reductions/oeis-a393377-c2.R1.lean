import OMAStatements.S_oeis_a393377_c2

-- Reduction oeis-a393377-c2.R1 of A393377: Minimum Mahler measure of all irreducible and non-cyclotomic quintic polynomials with coefficients in {-1, 0, 1}.
-- Credit: @adavidzh

namespace OMA.R_oeis_a393377_c2_R1
open OMA.S_oeis_a393377_c2
open Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℤ[X]), Nonempty (ℤ[X]) → (∀ i, p.coeff i ∈ ({-1, 0, 1} : Set ℤ)) → Irreducible p →
      p ≠ X → p ≠ -X → (∀ n : ℕ, p ≠ cyclotomic n ℤ ∧ p ≠ -cyclotomic n ℤ) →
      mahler lehmer ≤ mahler p

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℤ[X]), ¬ Nonempty (ℤ[X]) → (∀ i, p.coeff i ∈ ({-1, 0, 1} : Set ℤ)) → Irreducible p →
      p ≠ X → p ≠ -X → (∀ n : ℕ, p ≠ cyclotomic n ℤ ∧ p ≠ -cyclotomic n ℤ) →
      mahler lehmer ≤ mahler p

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a393377_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : Nonempty (ℤ[X])
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a393377_c2_R1
