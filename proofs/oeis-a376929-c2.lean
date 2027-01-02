import OMAStatements.S_oeis_a376929_c2
import Mathlib.Init

open OMA.S_oeis_a376929_c2

private def product (k : Nat) :=
  (104533*k+241)*(99330*k+229)*(46410*k+107)

private theorem admissible : ∀ p, prime p → ∃ k, ¬ p ∣ product k := by
  intro p hp
  by_cases h : p ∣ product 0
  · refine ⟨1, ?_⟩
    intro bad
    have hg := Nat.dvd_gcd h bad
    have hc : Nat.gcd (product 0) (product 1) = 1 := by decide +kernel
    rw [hc] at hg
    have := Nat.le_of_dvd (by decide : 0 < 1) hg
    have := hp.1
    omega
  · exact ⟨0,h⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a376929_c2.main := by
  intro h N
  obtain ⟨k,hk,hp,hq,hr⟩ := h 104533 241 99330 229 46410 107
    (by decide) (by decide) (by decide) admissible N
  refine ⟨210*(104533*k+241), by omega, ?_, ?_, ?_⟩
  · refine ⟨2,3,5,7,104533*k+241, ?_, ?_, ?_, ?_, hp,
      by decide, by decide, by decide, by omega, rfl⟩
    all_goals unfold prime; decide +kernel
  · refine ⟨13,17,99330*k+229, ?_, ?_, hq, by decide, by omega, by omega⟩
    all_goals unfold prime; decide +kernel
  · refine ⟨11,43,46410*k+107, ?_, ?_, hr, by decide, by omega, by omega⟩
    all_goals unfold prime; decide +kernel
