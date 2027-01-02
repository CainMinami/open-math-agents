import OMAReductions.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step opg-strange-series.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction opg-strange-series.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- Source: The residue argument follows @sturdy4days, https://lefttosolve.com/r/140451 (preceding interval).
-- H1 := ∀ n : ℕ, 301 < n → n ≤ 602 → ((n % 1024 = 111 ∧ (0x25b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df591 : ℕ).testBit ((n % 262144) / 1024) = true) ∨       (n % 1024 = 239 ∧ (0xffbffeee3eff7eeffebe68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eef : ℕ).testBit ((n % 262144) / 1024) = true)) →     let S : ℕ → ℕ := fun m => (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2     ∃ r : ℕ, S^[r] n < n

theorem OMA.solution : OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi h
  have hn : n % 1024 = n := Nat.mod_eq_of_lt (by omega)
  rcases h with ⟨hr, _⟩ | ⟨hr, _⟩ <;> omega
