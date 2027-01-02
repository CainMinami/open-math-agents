import OMAStatements.S_oeis_a178791_c2
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

open OMA.S_oeis_a178791_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a178791_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨chi p + (p:Int)^2*k, ?_, k, ?_⟩
      · calc
          weighted p = (p:Int)^3*k + (p:Int)*chi p := by omega
          _ = _ := by ring
      · ring
    · rintro ⟨m, hm, k, hk⟩
      refine ⟨k, ?_⟩
      calc
        weighted p - (p:Int)*chi p = p*(m-chi p) := by rw [hm]; ring
        _ = _ := by rw [hk]; ring
  · unfold prediction
    decide +kernel
  · unfold prediction
    decide +kernel
