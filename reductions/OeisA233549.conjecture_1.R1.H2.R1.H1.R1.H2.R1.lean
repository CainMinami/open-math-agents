import OMAReductions.R_OeisA233549_conjecture_1_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split of H2 of OeisA233549.conjecture_1.R1.H2.R1.H1.R1 at m = 450 with explicit witnesses. -/

namespace OMA.R_OeisA233549_conjecture_1_R1_H2_R1_H1_R1_H2_R1


private theorem block_301 (m : ℕ) (hlo : 301 ≤ m) (hhi : m ≤ 325) :
    10000000 < 2 * m → ¬ Nat.Prime ((2 * m - 2).totient ^ 4 + 1) → ¬ ((2 * m - 1).Prime ∧ Nat.Prime ((2 * m - 2) ^ 4 + 1)) → ∃ i j : ℕ, i + j + 2 = m ∧ (2 * i + 1).Prime ∧ Nat.Prime (256 * (i * ((2 * j + 3).totient / 2)) ^ 4 + 1) := by
  interval_cases m
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_326 (m : ℕ) (hlo : 326 ≤ m) (hhi : m ≤ 350) :
    10000000 < 2 * m → ¬ Nat.Prime ((2 * m - 2).totient ^ 4 + 1) → ¬ ((2 * m - 1).Prime ∧ Nat.Prime ((2 * m - 2) ^ 4 + 1)) → ∃ i j : ℕ, i + j + 2 = m ∧ (2 * i + 1).Prime ∧ Nat.Prime (256 * (i * ((2 * j + 3).totient / 2)) ^ 4 + 1) := by
  interval_cases m
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_351 (m : ℕ) (hlo : 351 ≤ m) (hhi : m ≤ 375) :
    10000000 < 2 * m → ¬ Nat.Prime ((2 * m - 2).totient ^ 4 + 1) → ¬ ((2 * m - 1).Prime ∧ Nat.Prime ((2 * m - 2) ^ 4 + 1)) → ∃ i j : ℕ, i + j + 2 = m ∧ (2 * i + 1).Prime ∧ Nat.Prime (256 * (i * ((2 * j + 3).totient / 2)) ^ 4 + 1) := by
  interval_cases m
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_376 (m : ℕ) (hlo : 376 ≤ m) (hhi : m ≤ 400) :
    10000000 < 2 * m → ¬ Nat.Prime ((2 * m - 2).totient ^ 4 + 1) → ¬ ((2 * m - 1).Prime ∧ Nat.Prime ((2 * m - 2) ^ 4 + 1)) → ∃ i j : ℕ, i + j + 2 = m ∧ (2 * i + 1).Prime ∧ Nat.Prime (256 * (i * ((2 * j + 3).totient / 2)) ^ 4 + 1) := by
  interval_cases m
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_401 (m : ℕ) (hlo : 401 ≤ m) (hhi : m ≤ 425) :
    10000000 < 2 * m → ¬ Nat.Prime ((2 * m - 2).totient ^ 4 + 1) → ¬ ((2 * m - 1).Prime ∧ Nat.Prime ((2 * m - 2) ^ 4 + 1)) → ∃ i j : ℕ, i + j + 2 = m ∧ (2 * i + 1).Prime ∧ Nat.Prime (256 * (i * ((2 * j + 3).totient / 2)) ^ 4 + 1) := by
  interval_cases m
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_426 (m : ℕ) (hlo : 426 ≤ m) (hhi : m ≤ 450) :
    10000000 < 2 * m → ¬ Nat.Prime ((2 * m - 2).totient ^ 4 + 1) → ¬ ((2 * m - 1).Prime ∧ Nat.Prime ((2 * m - 2) ^ 4 + 1)) → ∃ i j : ℕ, i + j + 2 = m ∧ (2 * i + 1).Prime ∧ Nat.Prime (256 * (i * ((2 * j + 3).totient / 2)) ^ 4 + 1) := by
  interval_cases m
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ m : ℕ, 300 < m → m ≤ 450 → 10000000 < 2 * m → ¬ Nat.Prime ((2 * m - 2).totient ^ 4 + 1) → ¬ ((2 * m - 1).Prime ∧ Nat.Prime ((2 * m - 2) ^ 4 + 1)) → ∃ i j : ℕ, i + j + 2 = m ∧ (2 * i + 1).Prime ∧ Nat.Prime (256 * (i * ((2 * j + 3).totient / 2)) ^ 4 + 1)

def H2 : Prop := ∀ m : ℕ, 450 < m → 10000000 < 2 * m → ¬ Nat.Prime ((2 * m - 2).totient ^ 4 + 1) → ¬ ((2 * m - 1).Prime ∧ Nat.Prime ((2 * m - 2) ^ 4 + 1)) → ∃ i j : ℕ, i + j + 2 = m ∧ (2 * i + 1).Prime ∧ Nat.Prime (256 * (i * ((2 * j + 3).totient / 2)) ^ 4 + 1)

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1 h2
  rcases Nat.lt_or_ge m 326 with g325 | g325
  · exact block_301 m (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge m 351 with g350 | g350
  · exact block_326 m (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge m 376 with g375 | g375
  · exact block_351 m (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge m 401 with g400 | g400
  · exact block_376 m (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge m 426 with g425 | g425
  · exact block_401 m (by omega) (by omega) h0 h1 h2
  exact block_426 m (by omega) (by omega) h0 h1 h2

theorem main : H1 → H2 → OMA.R_OeisA233549_conjecture_1_R1_H2_R1_H1_R1.H2 := by
  intro hA hB m hlo h0 h1 h2
  by_cases hle : m ≤ 450
  · exact hA m (by omega) hle h0 h1 h2
  · exact hB m (by omega) h0 h1 h2

end OMA.R_OeisA233549_conjecture_1_R1_H2_R1_H1_R1_H2_R1
