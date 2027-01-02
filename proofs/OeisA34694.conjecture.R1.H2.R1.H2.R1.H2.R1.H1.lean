import OMAReductions.R_OeisA34694_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Nat

private theorem C : (List.range' 2801 300).all (fun n => (List.range' 1 40).any fun k =>
    decide (4 * n * k + 1 ≤ 700 ^ 2 ∧ (4 * n * k + 1).gcd (factorial 700) = 1)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA34694_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh
  obtain ⟨k, hk, h⟩ := List.any_eq_true.1 <|
    List.all_eq_true.1 C n (List.mem_range'_1.2 (by omega))
  rw [List.mem_range'_1] at hk
  obtain ⟨hb, hg⟩ := of_decide_eq_true h
  have h1 : 4 * n * k + 1 ≠ 1 := by
    have := Nat.mul_pos (by omega : 0 < 4 * n) (by omega : 0 < k)
    omega
  have hm := (coprime_factorial_iff h1).1 hg
  have hp : (4 * n * k + 1).Prime := by
    by_contra hn
    have := minFac_sq_le_self (by omega : 0 < 4 * n * k + 1) hn
    nlinarith
  refine ⟨k, by omega, by omega, (coprime_factorial_iff h1).2 ?_⟩
  rw [hp.minFac_eq]
  have := Nat.le_mul_of_pos_right (4 * n) (by omega : 0 < k)
  omega
