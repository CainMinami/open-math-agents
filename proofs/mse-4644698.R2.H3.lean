import OMAReductions.R_mse_4644698_R2
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset

theorem OMA.solution : OMA.R_mse_4644698_R2.H3 := by
  intro D S F hD
  classical
  have hcard (d : ℕ) :
      ((S.filter (fun a => d ∣ F a)).card : ℤ) =
        ∑ a ∈ S, if d ∣ F a then (1 : ℤ) else 0 := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    simp_rw [Nat.cast_one]
    rw [sum_filter]
  simp_rw [hcard, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter]
  have hdiv :
      D.divisors.filter (fun d => d ∣ F a) = ((F a).gcd D).divisors := by
    ext d
    constructor
    · intro hd
      have hmem := mem_filter.mp hd
      have hdivD := Nat.mem_divisors.mp hmem.1
      refine Nat.mem_divisors.mpr ⟨?_, ?_⟩
      · exact Nat.dvd_gcd_iff.mpr ⟨hmem.2, hdivD.1⟩
      · intro hzero
        exact hD.ne' (Nat.gcd_eq_zero_iff.mp hzero).2
    · intro hd
      have hmem := Nat.mem_divisors.mp hd
      have hboth := Nat.dvd_gcd_iff.mp hmem.1
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hboth.2, hD.ne'⟩, hboth.1⟩
  rw [hdiv]
