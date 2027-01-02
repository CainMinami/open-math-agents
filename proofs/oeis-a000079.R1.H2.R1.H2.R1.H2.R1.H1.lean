import OMAReductions.R_oeis_a000079_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a000079.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a000079.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 302 < n → n ≤ 604 → (n % 256 = 71 ∨ n % 256 = 103 ∨ n % 256 = 167 ∨ n % 256 = 231) →     n % 8192 ∉ ([231, 423, 583, 615, 679, 935, 999, 1191, 1447, 1607, 1703, 2023, 2471, 2631, 2663, 3047, 3143, 3495, 3559, 3655, 3687, 3911, 4071, 4199, 4327, 4455, 4519, 4679, 4711, 5031, 5095, 5191, 5543, 5607, 5703, 5799, 5959, 6119, 6215, 6375, 6567, 6631, 6727, 6983, 7079, 7143, 7239, 7399, 7495, 7591, 7655, 7751, 7847, 7911, 8007, 8103, 8167] : List ℕ) →     ∃ k : ℕ, hailstoneStep^[k] n < n

theorem OMA.solution : OMA.R_oeis_a000079_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hnot
  have h : n = 327 ∨ n = 359 ∨ n = 423 ∨ n = 487 ∨ n = 583 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨34, by decide +kernel⟩
  · exact ⟨26, by decide +kernel⟩
  · exact (hnot (by decide)).elim
  · exact ⟨32, by decide +kernel⟩
  · exact (hnot (by decide)).elim
