import OMAReductions.R_oeis_a358339_c2_R2_H2_R1_H3_R1_H2_R1

-- Credit: @knewberg
namespace OMA.R_oeis_a358339_c2_R2_H2_R1_H3_R1_H2_R1_H3_R1
open OMA.S_oeis_a358339_c2

/-- The proved odd Black comparisons at and above 313. -/
def H1 : Prop :=
  ∀ n : ℕ, 313 ≤ n → n%2=1 → n<555 → A n (n+3) < A (n+1) (n+3)

/-- The remaining 144 odd Black comparisons. -/
def H2 : Prop :=
  ∀ n : ℕ, 24 ≤ n → n%2=1 → n<313 →
    A (n+1) (n+3) ≠ 0 → A n (n+3) < A (n+1) (n+3)

theorem main : H1 → H2 → OMA.R_oeis_a358339_c2_R2_H2_R1_H3_R1_H2_R1.H3 := by
  intro large small n lo odd hi nz
  by_cases e : 313 ≤ n
  · exact large n e odd hi
  exact small n lo odd (by omega) nz

end OMA.R_oeis_a358339_c2_R2_H2_R1_H3_R1_H2_R1_H3_R1
