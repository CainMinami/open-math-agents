import OMAReductions.R_OeisA238585_conjecture_2_R1_H2_R1_H3_R2
import Mathlib

/-! Separation of primes from higher prime powers using a von Mangoldt moment. -/

open Finset
open scoped ArithmeticFunction.vonMangoldt

private theorem squareD (x q : ℕ) (hx : 0 < x) (hq : q.Prime)
    (hs : IsSquare (q^2 + x^2)) : q^2 = 2*x+1 := by
  obtain ⟨t,ht⟩ := hs
  have hp := hq.pos
  have hxt : x < t := by nlinarith
  have he : (t-x)*(t+x) = q*q := by
    rw [Nat.sub_mul]
    apply Nat.sub_eq_of_eq_add
    nlinarith
  have hl : t-x < q := by
    by_contra! h
    have htg : q < t+x := by omega
    have hh := Nat.mul_lt_mul_of_pos_left htg hp
    exact hh.not_ge (he ▸ Nat.mul_le_mul_right (t+x) h)
  have hd : q ∣ (t-x)*(t+x) := by rw [he]; exact dvd_mul_right _ _
  have hd' := (hq.dvd_mul.mp hd).resolve_left
    (fun h => hl.not_ge (Nat.le_of_dvd (by omega) h))
  obtain ⟨u,hu⟩ := hd'
  rw [hu,mul_left_comm] at he
  have hprod := Nat.eq_of_mul_eq_mul_left hp he
  have h1 : t-x = 1 := ((Nat.dvd_prime hq).mp ⟨u,hprod.symm⟩).resolve_right hl.ne
  have htx : t = x+1 := by omega
  rw [htx] at ht
  nlinarith

theorem OMA.solution : OMA.R_OeisA238585_conjecture_2_R1_H2_R1_H3_R2.H1 := squareD
