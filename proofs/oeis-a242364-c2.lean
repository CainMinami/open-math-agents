import OMAStatements.S_oeis_a242364_c2

open OMA.S_oeis_a242364_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a242364_c2.main) := by
  rintro ⟨_, h2⟩
  have h3 := (h2 3 (by omega)).1
  have hg3 : g 3 = {4, -1} := by
    simp [g, generation, candidates]
    decide
  rw [hg3] at h3
  have hcard : (({4, -1} : Finset ℤ).filter Even).card = 1 := by decide
  have hfib : 2 * Nat.fib (3 - 2) = 2 := by decide
  omega
