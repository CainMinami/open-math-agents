import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3_H1_R1
import Mathlib

/-! Sub-split of `Erdos11.erdos_11.variants.two_pow_two.R1.H1.R3.H1.R1.H2`: explicit witnesses for `300 < n ≤ 1100`, open tail above. -/

namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3_H1_R1_H2_R1

private theorem block_301 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨303, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨311, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨319, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_326 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨327, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨335, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨341, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_351 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨349, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨359, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨367, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_376 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨373, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨383, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨391, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_401 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact ⟨399, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨407, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨415, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨421, 2, (by decide +kernel), (by norm_num)⟩

private theorem block_426 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨431, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨439, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨447, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_451 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨455, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨463, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨471, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_476 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨479, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨487, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨493, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_501 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨503, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨511, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨519, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_526 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨527, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨535, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨543, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_551 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨551, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨559, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨565, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_576 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨573, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨583, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨591, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_601 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact ⟨599, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨607, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨615, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨623, 1, (by decide +kernel), (by norm_num)⟩

private theorem block_626 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨631, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨633, 3, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨647, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_651 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨655, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨663, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨671, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_676 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨679, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨687, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨695, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_701 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨703, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨709, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨719, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_726 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨727, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨733, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨743, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_751 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨751, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨759, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨767, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_776 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨773, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨781, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨791, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_801 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact ⟨799, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨807, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨815, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨823, 1, (by decide +kernel), (by norm_num)⟩

private theorem block_826 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨831, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨839, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨817, 5, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_851 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨853, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨863, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨871, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_876 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨879, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨887, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨895, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_901 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨903, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨911, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨919, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_926 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨921, 3, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨935, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨943, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_951 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨951, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨959, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨967, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_976 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨973, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨983, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨991, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_1001 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact ⟨997, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨1007, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨1015, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨1023, 1, (by decide +kernel), (by norm_num)⟩

private theorem block_1026 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨1031, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨1039, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨1047, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_1051 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨1055, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨1063, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨1069, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

private theorem block_1076 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) :
    n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨1079, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨1087, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact ⟨1095, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)
  · intro h0 h1 h2; exact absurd h0 (by decide)

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 1100 → n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e

def H2 : Prop := ∀ n : ℕ, 1100 < n → n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 → ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  rcases Nat.lt_or_ge n 326 with g325 | g325
  · exact block_301 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 351 with g350 | g350
  · exact block_326 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 376 with g375 | g375
  · exact block_351 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 401 with g400 | g400
  · exact block_376 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 426 with g425 | g425
  · exact block_401 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 451 with g450 | g450
  · exact block_426 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 476 with g475 | g475
  · exact block_451 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 501 with g500 | g500
  · exact block_476 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 526 with g525 | g525
  · exact block_501 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 551 with g550 | g550
  · exact block_526 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 576 with g575 | g575
  · exact block_551 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 601 with g600 | g600
  · exact block_576 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 626 with g625 | g625
  · exact block_601 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 651 with g650 | g650
  · exact block_626 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 676 with g675 | g675
  · exact block_651 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 701 with g700 | g700
  · exact block_676 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 726 with g725 | g725
  · exact block_701 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 751 with g750 | g750
  · exact block_726 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 776 with g775 | g775
  · exact block_751 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 801 with g800 | g800
  · exact block_776 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 826 with g825 | g825
  · exact block_801 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 851 with g850 | g850
  · exact block_826 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 876 with g875 | g875
  · exact block_851 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 901 with g900 | g900
  · exact block_876 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 926 with g925 | g925
  · exact block_901 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 951 with g950 | g950
  · exact block_926 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 976 with g975 | g975
  · exact block_951 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 1001 with g1000 | g1000
  · exact block_976 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 1026 with g1025 | g1025
  · exact block_1001 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 1051 with g1050 | g1050
  · exact block_1026 n (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge n 1076 with g1075 | g1075
  · exact block_1051 n (by omega) (by omega) h0 h1 h2
  exact block_1076 n (by omega) (by omega) h0 h1 h2

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3_H1_R1.H2 := by
  intro hA hB n hlb h0 h1 h2
  by_cases hle : n ≤ 1100
  · exact hA n hlb hle h0 h1 h2
  · exact hB n (by omega) h0 h1 h2

end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3_H1_R1_H2_R1
