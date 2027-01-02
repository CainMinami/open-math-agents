import OMAReductions.R_oeis_a119748_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

open OMA.R_oeis_a119748_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a119748_R1_H1_R1.H1 := by
  intro m D _hm hd hits B mass
  unfold mass
  have hit_period (m d B : ℕ) :
      hits m d B = B/d*hits m d d + hits m d (B%d) := by
    have step (k : ℕ) : hits m d (d+k)=hits m d d + hits m d k := by
      unfold hits
      simp only [card_filter]
      rw [sum_range_add]
      congr 1
      apply sum_congr rfl
      intro i _
      have eq : (d+i+1)^2%d=(i+1)^2%d := by
        rw [add_assoc,Nat.pow_mod,Nat.add_mod_left,← Nat.pow_mod]
      rw [eq]
    have rep (q r : ℕ) : hits m d (d*q+r) = q*hits m d d+hits m d r := by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show d*(q+1)+r=d+(d*q+r) by ring,step,ih]
        ring
    simpa only [Nat.div_add_mod] using rep (B/d) (B%d)
  let F := fun i : ℕ => m-(i+1)^2
  have convertHit (d : ℕ) : B/d*hits m d d+hits m d (B%d) =
      ((range B).filter fun i => d ∣ F i).card := by
    rw [← hit_period]
    unfold hits
    apply congrArg Finset.card
    apply filter_congr
    intro i hi
    have lim : i+1 ≤ Nat.sqrt (m-2) := mem_range.mp hi
    have low : (i+1)^2 ≤ m := by rw [sq]; exact (Nat.le_sqrt.mp lim).trans (Nat.sub_le _ _)
    exact Nat.modEq_iff_dvd' low
  have eq (i : ℕ) :
      (∑ d ∈ D.divisors, if d ∣ F i then μ d else 0) =
      if D.Coprime (F i) then (1:ℤ) else 0 := by
    have fil : (D.divisors.filter fun d => d ∣ F i) = (Nat.gcd D (F i)).divisors := by
      ext d
      simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hd,Nat.gcd_ne_zero_left hd,
        ne_eq,not_false_eq_true,and_true]
    rw [← sum_filter,fil,← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  calc
    _ = ∑ d ∈ D.divisors, ∑ i ∈ range B, if d ∣ F i then μ d else 0 := by
      apply sum_congr rfl
      intro d _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,← convertHit]
    _ = _ := by
      rw [sum_comm]
      simp_rw [eq]
      rw [sum_boole]
