import OMAStatements.S_oeis_a383274_c2
import Mathlib.Init

open OMA.S_oeis_a383274_c2

private theorem primeThree : prime 3 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (show 0 < 3 by decide) hd
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h with h | h | h | h <;> subst d <;> revert hd <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a383274_c2.main := by
  have hs : S 3 = 454 := by decide +kernel
  have hw : W 3 = 9430 := by decide +kernel
  have ha : a 0 = 1 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have he := h 3 primeThree (by decide) 1 1 (by decide)
    rw [hs] at he
    revert he
    decide
  · intro h
    have he := h 3 primeThree (by decide)
    rw [hw] at he
    revert he
    decide
  · rw [ha,hs] <;> decide
  · rw [ha,hw] <;> decide
