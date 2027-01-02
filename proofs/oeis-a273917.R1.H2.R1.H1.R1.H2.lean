import OMAReductions.R_oeis_a273917_R1_H2_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a273917_R1_H2_R1_H1_R1.H2 := by
  intro t f inequality
  by_contra! contra
  by_cases ex : ∃ a ∈ t, f a ≠ 0
  · obtain ⟨a,ha,hfa⟩ := ex
    have vanish (b : ℕ × ℕ) (hb : b ∈ t) (hne : b ≠ a) : f b = 0 :=
      contra a ha b hb (Ne.symm hne) hfa
    rw [sum_eq_single_of_mem a ha (fun b hb hne => by rw [vanish b hb hne]; norm_num),
      sum_eq_single_of_mem a ha vanish] at inequality
    exact lt_irrefl _ inequality
  · push Not at ex
    rw [sum_eq_zero (fun a ha => by rw [ex a ha]; norm_num),sum_eq_zero ex] at inequality
    norm_num at inequality
