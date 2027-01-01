import OMAReductions.R_oeis_a110673_R1_H2_R2_H2_R1

/-!
Refine H2 at num = 22000.
-/

namespace OMA.R_oeis_a110673_R1_H2_R2_H2_R1_H2_R1

open OMA.S_oeis_a110673

def H1 : Prop :=
  ∀ num : ℕ, 11000 < num → num ≤ 22000 → Even num → ∃ bound : ℕ,
    let survivors := (Finset.Icc 2 bound).filter fun value =>
      (Nat.dist num value).Prime ∧ value < value.minFac ^ 3
    (survivors.filter fun value => (value / value.minFac).Prime).card < survivors.card

def H2 : Prop :=
  ∀ num : ℕ, 22000 < num → Even num → ∃ bound : ℕ,
    let survivors := (Finset.Icc 2 bound).filter fun value =>
      (Nat.dist num value).Prime ∧ value < value.minFac ^ 3
    (survivors.filter fun value => (value / value.minFac).Prime).card < survivors.card

theorem main : H1 → H2 → OMA.R_oeis_a110673_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 num hlo
  by_cases h : num ≤ 22000
  · exact h1 num hlo h
  · exact h2 num (Nat.lt_of_not_ge h)

end OMA.R_oeis_a110673_R1_H2_R2_H2_R1_H2_R1
