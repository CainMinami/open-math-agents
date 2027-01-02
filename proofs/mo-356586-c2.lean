import OMAStatements.S_mo_356586_c2
import Mathlib.Init

open OMA.S_mo_356586_c2

theorem OMA.solution : type_of% @OMA.S_mo_356586_c2.main := by
  intro m n t hm hn
  refine ⟨?_, ?_, ?_⟩
  · intro x y z h
    unfold Standard at h
    unfold labelXY
    split <;> omega
  · intro x y z u v h k he
    unfold Standard at h k
    unfold labelXY at he
    split at he <;> split at he <;> omega
  · constructor
    · intro h
      obtain ⟨x, y, hxy, hj⟩ := h (n - 1) (m - 1) (by omega) (by omega)
      unfold Standard at hxy
      unfold labelXY at hj
      split at hj <;> omega
    · intro ht z j hz hj
      by_cases he : j = m
      · refine ⟨0, t - z, ?_, ?_⟩
        · unfold Standard
          omega
        · exact he.symm
      · refine ⟨t - z - j, j, ?_, ?_⟩
        · unfold Standard
          omega
        · unfold labelXY
          split <;> omega
