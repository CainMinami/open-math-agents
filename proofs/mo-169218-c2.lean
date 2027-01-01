import OMAStatements.S_mo_169218_c2

open OMA.S_mo_169218_c2

private theorem finiteS (n : ℕ) : (S n).Finite := by
  have anti : IsAntichain (· ≤ ·) (S n) := by
    intro a ha b hb hne hab
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have h : (∑ i, (1 : ℚ) / b i) < ∑ i, (1 : ℚ) / a i := by
      apply Finset.sum_lt_sum
      · intro i _
        exact one_div_le_one_div_of_le (by exact_mod_cast ha.1 i) (by exact_mod_cast hab i)
      · exact ⟨j, Finset.mem_univ _, one_div_lt_one_div_of_lt
          (by exact_mod_cast ha.1 j) (by exact_mod_cast lt_of_le_of_ne (hab j) hj)⟩
    rw [ha.2.2, hb.2.2] at h
    exact lt_irrefl _ h
  exact anti.finite_of_partiallyWellOrderedOn (Set.isPWO_of_wellQuasiOrderedLE _)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_169218_c2.main) := by
  rintro ⟨extra, _, bound⟩
  have sub : (Sstar 4).ncard ≤ (S 4).ncard :=
    Set.ncard_le_ncard (fun _ h => h.1) (finiteS 4)
  have h := bound 4 (by decide)
  rw [show Finset.Ico 3 4 = ({3} : Finset ℕ) by decide, Finset.sum_singleton] at h
  omega
