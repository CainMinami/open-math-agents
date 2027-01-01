import OMAReductions.R_oeis_a210184_R1

-- Credit: @PaulClark4AWC

open OMA.S_oeis_a210184

/-- The only even prime is `2`, and modulo `2` the factorials take both residues:
`0! = 1` gives residue `1` and `2! = 2` gives residue `0`. The residue set is contained in
`{0, 1}`, so it is finite with exactly two elements, and `2 < 2 * 2`. -/
theorem OMA.solution : OMA.R_oeis_a210184_R1.H1 := by
  intro p hp hprime
  have h2 : p = 2 := by
    have := (Nat.Prime.eq_one_or_self_of_dvd hprime 2 (Nat.dvd_of_mod_eq_zero hp))
    omega
  subst h2
  have hsub : ({0, 1} : Set ℕ) ⊆ Set.range fun m : ℕ => Nat.factorial m % 2 := by
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
  have hfin : (Set.range fun m : ℕ => Nat.factorial m % 2).Finite := by
    apply (Set.finite_Iio 2).subset
    rintro x ⟨m, rfl⟩
    exact Nat.mod_lt _ (by norm_num)
  have hcard : ({0, 1} : Set ℕ).ncard = 2 := Set.ncard_pair (by norm_num)
  have hle := Set.ncard_le_ncard hsub hfin
  unfold numFactorialResidues
  omega
