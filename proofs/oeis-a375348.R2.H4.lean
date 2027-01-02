import OMAReductions.R_oeis_a375348_R2
import Mathlib

open Finset Filter Topology OMA.S_oeis_a375348
open OMA.R_oeis_a375348_R2

theorem OMA.solution : OMA.R_oeis_a375348_R2.H4 := by
  intro L diag shifts H hH
  have hp : (0:ℝ) < H := by exact_mod_cast hH
  have one (i j : ℕ) : ∀ᶠ N : ℕ in atTop,
      L N (Nat.dist i j) ≤ (if i = j then 9*(N:ℝ) else 0) + (1/(H:ℝ))*N := by
    by_cases eq : i = j
    · subst j
      filter_upwards with N
      simp only [Nat.dist_eq_zero (rfl : i = i), if_true]
      exact (diag N).trans (le_add_of_nonneg_right (by positivity))
    · have pos : 0 < Nat.dist i j := Nat.dist_pos_of_ne eq
      simpa only [if_neg eq,zero_add] using shifts _ pos (1/H) (by positivity)
  have all : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range H, ∀ j ∈ range H,
      L N (Nat.dist i j) ≤ (if i = j then 9*(N:ℝ) else 0) + (1/(H:ℝ))*N := by
    exact (eventually_all_finset _).mpr fun i _ => (eventually_all_finset _).mpr fun j _ => one i j
  filter_upwards [all] with N h
  calc
    _ ≤ ∑ _i ∈ range H, 10*(N:ℝ) := by
      apply sum_le_sum
      intro i hi
      apply (sum_le_sum (h i hi)).trans
      rw [sum_add_distrib, sum_ite_eq, if_pos hi, sum_const,card_range,nsmul_eq_mul]
      field_simp
      linarith
    _ = _ := by simp; ring
