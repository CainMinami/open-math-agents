import OMAReductions.R_oeis_a176545_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a176545_R1_H1_R1.H1 := by
  intro k _ _ hp hk
  subst k
  have hp' : Nat.Prime 4881 := hp
  have hd : (3 : ℕ) ∣ 4881 := ⟨1627, rfl⟩
  rcases hp'.eq_one_or_self_of_dvd 3 hd with h | h
  · exact ((by decide : (3 : ℕ) ≠ 1) h).elim
  · exact ((by decide : (3 : ℕ) ≠ 4881) h).elim
