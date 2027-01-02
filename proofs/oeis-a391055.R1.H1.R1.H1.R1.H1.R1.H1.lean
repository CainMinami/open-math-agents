import OMAReductions.R_oeis_a391055_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! A two-adic estimate for the visits to a growth class.

At a transition with 2q = 3p+1 the excess of the valuation of p+1
over two drops by exactly the indicator of p = 7 mod 8. All other
steps contribute only the excess at their destination to our upper
bound. H4 tests one product over these other steps.
-/

open OMA.S_oeis_a391055 Finset

set_option maxHeartbeats 850000 in
theorem OMA.solution : OMA.R_oeis_a391055_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro p q h V
  have eqn : 3*(p+1) = 2*(q+1) := by omega
  have he := congrArg (fun n : ℕ => n.factorization 2) eqn
  rw [Nat.factorization_mul (by decide : (3:ℕ) ≠ 0) (by omega),
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) (by omega),
    Finsupp.add_apply,Finsupp.add_apply,Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2:ℕ) ∣ 3)] at he
  have hc := Nat.prime_two.pow_dvd_iff_le_factorization (k:=3) (show p+1 ≠ 0 by omega)
  unfold V
  split <;> omega
