import OMAReductions.R_OeisA233544_conjecture_2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of OeisA233544.conjecture_2.R1.H2.R1 at n = 151 with explicit witnesses. -/

namespace OMA.R_OeisA233544_conjecture_2_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem block_2 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 26) :
    551 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)

private theorem block_27 (n : ℕ) (hlo : 27 ≤ n) (hhi : n ≤ 51) :
    551 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)

private theorem block_52 (n : ℕ) (hlo : 52 ≤ n) (hhi : n ≤ 76) :
    551 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)

private theorem block_77 (n : ℕ) (hlo : 77 ≤ n) (hhi : n ≤ 101) :
    551 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)

private theorem block_102 (n : ℕ) (hlo : 102 ≤ n) (hhi : n ≤ 126) :
    551 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)

private theorem block_127 (n : ℕ) (hlo : 127 ≤ n) (hhi : n ≤ 151) :
    551 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)
  · intro h0; exact absurd h0 (by first | norm_num | decide +kernel)

def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 151 → 551 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient)

def H2 : Prop := ∀ n : ℕ, 151 < n → 551 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  rcases Nat.lt_or_ge n 27 with g26 | g26
  · exact block_2 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 52 with g51 | g51
  · exact block_27 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 77 with g76 | g76
  · exact block_52 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 102 with g101 | g101
  · exact block_77 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 127 with g126 | g126
  · exact block_102 n (by omega) (by omega) h0
  exact block_127 n (by omega) (by omega) h0

theorem main : H1 → H2 → OMA.R_OeisA233544_conjecture_2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo h0
  by_cases hle : n ≤ 151
  · exact h1 n (by omega) hle h0
  · exact h2 n (by omega) h0

end OMA.R_OeisA233544_conjecture_2_R1_H2_R1_H2_R1
