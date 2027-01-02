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
theorem OMA.solution : OMA.R_oeis_a391055_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro a S j
  let b := fun i => (a i+1) / Nat.gcd (a i+1) 4
  have pos (i : ℕ) : b i ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_right _ (by decide))).ne'
  have he (i : ℕ) : (b i).factorization 2 = (a i+1).factorization 2 - 2 := by
    unfold b
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd (by omega) (by decide),Finsupp.tsub_apply,
      Finsupp.inf_apply,show (4:ℕ).factorization 2 = 2 from Nat.factorization_pow_self (n:=2) Nat.prime_two]
    omega
  have hz : (∏ i ∈ S, b i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pos i
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (pow_ne_zero 4 hz),Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul,Nat.factorization_prod_apply (fun i _ => pos i)]
  simp only [he]
  omega
