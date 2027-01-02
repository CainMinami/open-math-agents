import OMAStatements.S_oeis_a176042_c2
import Mathlib.Init

open OMA.S_oeis_a176042_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a176042_c2.main := by
  intro a b c d h
  have types : (a=4 ∧ b=0 ∧ c=0 ∧ d=0) ∨
      (a=2 ∧ b=0 ∧ c=0 ∧ d=1) ∨
      (a=1 ∧ b=1 ∧ c=1 ∧ d=0) ∨
      (a=0 ∧ b=3 ∧ c=0 ∧ d=0) ∨
      (a=0 ∧ b=0 ∧ c=0 ∧ d=2) := by
    have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hb with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;> omega
  rcases types with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨[[0,2,4],[0,3,5],[1,2,5],[1,3,4]], by decide +kernel⟩
  · exact ⟨[[0,2,4],[1,3,5],[0,3,4,1,2,5]], by decide +kernel⟩
  · exact ⟨[[0,2,4],[0,3,1,5],[1,2,5,3,4]], by decide +kernel⟩
  · exact ⟨[[0,2,1,3],[0,4,1,5],[2,4,3,5]], by decide +kernel⟩
  · exact ⟨[[0,2,1,4,3,5],[0,3,1,5,2,4]], by decide +kernel⟩
