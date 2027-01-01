import OMAReductions.R_oeis_a243956_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a243956.R1.H2.R1.H2.R1.H2.R1 at n = 1076 with explicit witnesses. -/

namespace OMA.R_oeis_a243956_R1_H2_R1_H2_R1_H2_R1_H2_R1


private theorem block_1002 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n ≤ 1026) :
    1863 < n → ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1027 (n : ℕ) (hlo : 1027 ≤ n) (hhi : n ≤ 1051) :
    1863 < n → ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1052 (n : ℕ) (hlo : 1052 ≤ n) (hhi : n ≤ 1076) :
    1863 < n → ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ n : ℕ, 1001 < n → n ≤ 1076 → 1863 < n → ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime

def H2 : Prop := ∀ n : ℕ, 1076 < n → 1863 < n → ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  rcases Nat.lt_or_ge n 1027 with g1026 | g1026
  · exact block_1002 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 1052 with g1051 | g1051
  · exact block_1027 n (by omega) (by omega) h0
  exact block_1052 n (by omega) (by omega) h0

theorem main : H1 → H2 → OMA.R_oeis_a243956_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB n hlo h0
  by_cases hle : n ≤ 1076
  · exact hA n (by omega) hle h0
  · exact hB n (by omega) h0

end OMA.R_oeis_a243956_R1_H2_R1_H2_R1_H2_R1_H2_R1
