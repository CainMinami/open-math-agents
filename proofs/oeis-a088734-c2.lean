import OMAStatements.S_oeis_a088734_c2

open OMA.S_oeis_a088734_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088734_c2.main) := by
  intro h
  have second : TermAt 2 23 := by
    refine ⟨by decide, 3, by decide, by decide, by decide, ?_⟩
    intro q hq hp
    have hmin := hp.two_le
    have : q = 2 := by omega
    subst q
    decide
  exact (by decide : 23 ∉ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ))
    ((h 23).mp ⟨by decide, 2, second⟩)
