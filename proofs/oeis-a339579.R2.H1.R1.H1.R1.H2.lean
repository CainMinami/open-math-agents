import OMAReductions.R_oeis_a339579_R2_H1_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

theorem OMA.solution : OMA.R_oeis_a339579_R2_H1_R1_H1_R1.H2 := by
  intro n L X hn top cop i hi
  have upper := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^L)).mp top
  have lo : n ≤ n*2^i := Nat.le_mul_of_pos_right _ (by positivity)
  have bound : n*2^i ≤ X^3 :=
    (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) hi.le)).trans upper
  let q := (n*2^i-1).minFac
  have pq : q.Prime := Nat.minFac_prime (by omega)
  have rel := Nat.coprime_prod_right_iff.mp cop i (mem_range.mpr hi)
  have gt : X < q := by
    by_contra! bad
    have mem : q ∈ (Icc 2 X).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨pq.two_le,bad⟩,pq⟩
    have dvd := Nat.dvd_gcd (dvd_prod_of_mem (fun a => a) mem) (Nat.minFac_dvd (n*2^i-1))
    rw [Nat.coprime_iff_gcd_eq_one.mp rel] at dvd
    exact pq.not_dvd_one dvd
  exact lt_of_le_of_lt ((Nat.sub_le _ _).trans bound) (Nat.pow_lt_pow_left gt (by decide))
