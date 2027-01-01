import OMAStatements.S_mo_402208_c2

open OMA.S_mo_402208_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402208_c2.main) := by
  intro h
  have ht : 5 ∈ twins 24 := by
    unfold twins
    rw [Finset.mem_filter, Finset.mem_Icc]
    norm_num
  have hs := (h.1 24 (by decide) 5 ht).1 (by decide)
  rw [survivors, Finset.mem_filter] at hs
  exact (hs.2 29 (by rw [Finset.mem_Icc]; decide) (by norm_num) (by decide)).1
    (by decide)
