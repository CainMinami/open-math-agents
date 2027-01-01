import OMAReductions.R_oeis_a074987_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a074987.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a074987.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 300 → 1806 ^ 2 ∣ n → 8 ∣ n →     (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),       p ∣ n → p ^ 2 ∣ n) →     (5 ∣ n ∧ 13 ∣ n ∧ 29 ∣ n ∧ 173 ∣ n ∧ 3613 ∣ n ∧ 59 ∣ n ∧ 347 ∣ n ∧ 11 ∣ n ∧       53 ∣ n ∧ 79 ∣ n ∧ 131 ∣ n ∧ 157 ∣ n ∧ 211 ∣ n) →     ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

theorem OMA.solution : OMA.R_oeis_a074987_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn hmax hdiv
  have h : 1806 ^ 2 ≤ 300 := (Nat.le_of_dvd hn hdiv).trans hmax
  exact absurd h (by decide)
