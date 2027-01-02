import OMAStatements.S_mo_118393

-- Reduction mo-118393.R3 of Does the $n$-gonal billiards conjecture follow from the $m$-gonal conjecture when $m>n$?
-- Credit: @adavidzh

namespace OMA.R_mo_118393_R3
open OMA.S_mo_118393
open scoped RealInnerProductSpace

/-- First half. -/
def H1 : Prop :=
  ∀ (n m : ℕ), n % 2 = 0 → 3 ≤ n → n < m →
    NGonalBilliardsConjecture m → NGonalBilliardsConjecture n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n m : ℕ), n % 2 ≠ 0 → 3 ≤ n → n < m →
    NGonalBilliardsConjecture m → NGonalBilliardsConjecture n

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_118393.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n m
  by_cases hc : n % 2 = 0
  · exact @h1 n m hc
  · exact @h2 n m hc

end OMA.R_mo_118393_R3
