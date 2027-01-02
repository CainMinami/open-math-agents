import OMAStatements.S_mo_454742_c2

-- Reduction mo-454742-c2.R1 of Number of solutions of overdetermined quadratic polynomial equations
-- Credit: @adavidzh

namespace OMA.R_mo_454742_c2_R1
open OMA.S_mo_454742_c2
open MvPolynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (n m : ℕ), n % 2 = 0 → n < m →
    ∀ F : Fin m → MvPolynomial (Fin n) ℂ, LinearIndependent ℂ F →
    (∀ i, (F i).totalDegree = 2) →
    ∀ Z : Set (Fin n → ℂ), Z = {x | ∀ i, eval x (F i) = 0} → Z.Finite →
    let r := (n + 2).choose 2 - m
    Z.ncard < (if r ≤ 4 then r else bound (min n (r - 2))) + 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (n m : ℕ), n % 2 ≠ 0 → n < m →
    ∀ F : Fin m → MvPolynomial (Fin n) ℂ, LinearIndependent ℂ F →
    (∀ i, (F i).totalDegree = 2) →
    ∀ Z : Set (Fin n → ℂ), Z = {x | ∀ i, eval x (F i) = 0} → Z.Finite →
    let r := (n + 2).choose 2 - m
    Z.ncard < (if r ≤ 4 then r else bound (min n (r - 2))) + 1

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_454742_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n m
  by_cases hc : n % 2 = 0
  · exact @h1 n m hc
  · exact @h2 n m hc

end OMA.R_mo_454742_c2_R1
