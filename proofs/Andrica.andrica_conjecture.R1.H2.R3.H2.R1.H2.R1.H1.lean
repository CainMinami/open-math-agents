import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R3_H2_R1_H2_R1

-- Credit: @Qwert-ly

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro x hlo hhi hodd
  -- Entry x / 2 - 167 of the table is half of an offset d with x ^ 2 + d coprime to 666!.
  have key : ∀ x < 667, 333 < x → x % 2 = 1 →
      let y := x ^ 2 + 2 * [6, 11, 10, 6, 5, 1, 2, 21, 1, 12, 3, 2, 11, 8, 1, 8, 5, 1, 6, 2,
        1, 11, 5, 8, 6, 2, 1, 8, 8, 5, 8, 9, 4, 3, 2, 7, 2, 14, 8, 5,
        9, 1, 6, 8, 1, 2, 2, 1, 3, 9, 2, 5, 8, 1, 11, 3, 1, 5, 8, 1,
        2, 14, 14, 18, 2, 4, 9, 5, 4, 9, 2, 1, 9, 3, 2, 3, 2, 8, 6, 12,
        2, 11, 8, 1, 2, 9, 2, 9, 3, 1, 3, 5, 8, 5, 11, 8, 6, 3, 5, 2,
        9, 7, 3, 6, 5, 12, 2, 1, 6, 6, 1, 12, 14, 1, 11, 6, 10, 3, 8, 1,
        8, 2, 4, 11, 9, 4, 9, 6, 5, 2, 3, 16, 5, 5, 1, 2, 2, 1, 3, 2,
        2, 9, 5, 8, 2, 11, 4, 8, 5, 7, 8, 6, 8, 9, 6, 23, 11, 3, 1, 6,
        9, 4, 6, 18, 2, 2][x / 2 - 167]!
      y ∈ Finset.Ioo (x ^ 2) (x * (x + 1)) ∧ (y % 6 = 1 ∨ y % 6 = 5) ∧
        y.gcd (Nat.factorial 666) = 1 := by
    decide +kernel
  have ⟨h1, h2, h3⟩ := key x (by omega) hlo hodd
  exact ⟨_, h1, h2, fun q hq _ _ hd =>
    hq.not_dvd_one (h3 ▸ Nat.dvd_gcd hd (hq.dvd_factorial.2 (by omega)))⟩
