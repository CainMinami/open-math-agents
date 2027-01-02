import OMAReductions.R_mo_446506_R1
import Mathlib

/-! H2 of mo-446506.R1: explicit witnesses for a up to 249. -/

namespace OMA.R_mo_446506_R1_H2_R1

open OMA.R_mo_446506_R1

private theorem block_0 (a : ℕ) (hlo : 0 ≤ a) (hhi : a ≤ 24) :
    1 < 4 * a + 1 → ¬ Nat.Prime (4 * a + 1) → ∃ x y z : ℕ, 16 * a + 5 = x ^ 2 + y ^ 2 + z ^ 4 := by
  interval_cases a
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1, 6, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, 9, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 10, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 9, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 12, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 14, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, 15, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 15, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 15, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, 17, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 18, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 18, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨7, 18, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_25 (a : ℕ) (hlo : 25 ≤ a) (hhi : a ≤ 49) :
    1 < 4 * a + 1 → ¬ Nat.Prime (4 * a + 1) → ∃ x y z : ℕ, 16 * a + 5 = x ^ 2 + y ^ 2 + z ^ 4 := by
  interval_cases a
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨4, 18, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨12, 18, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 22, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 22, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 20, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 23, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 23, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 24, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 24, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, 25, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 25, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 26, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨15, 22, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨7, 26, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨0, 26, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_50 (a : ℕ) (hlo : 50 ≤ a) (hhi : a ≤ 74) :
    1 < 4 * a + 1 → ¬ Nat.Prime (4 * a + 1) → ∃ x y z : ℕ, 16 * a + 5 = x ^ 2 + y ^ 2 + z ^ 4 := by
  interval_cases a
  · intro h0 h1; exact ⟨6, 12, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 28, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 14, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨18, 23, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 28, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 25, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 30, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨7, 30, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, 31, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 31, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 31, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨12, 30, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 32, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, 33, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 33, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 34, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨10, 33, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_75 (a : ℕ) (hlo : 75 ≤ a) (hhi : a ≤ 99) :
    1 < 4 * a + 1 → ¬ Nat.Prime (4 * a + 1) → ∃ x y z : ℕ, 16 * a + 5 = x ^ 2 + y ^ 2 + z ^ 4 := by
  interval_cases a
  · intro h0 h1; exact ⟨7, 34, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨7, 34, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨0, 34, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨14, 33, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 36, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 26, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 36, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨22, 25, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 36, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨23, 30, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 38, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 38, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨10, 36, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨7, 38, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 39, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 39, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 39, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_100 (a : ℕ) (hlo : 100 ≤ a) (hhi : a ≤ 124) :
    1 < 4 * a + 1 → ¬ Nat.Prime (4 * a + 1) → ∃ x y z : ℕ, 16 * a + 5 = x ^ 2 + y ^ 2 + z ^ 4 := by
  interval_cases a
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1, 18, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, 32, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨7, 18, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, 41, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 41, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨7, 38, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 42, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 42, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨7, 42, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨4, 42, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨14, 41, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨14, 41, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨12, 42, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 36, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 44, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 36, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 44, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨15, 42, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_125 (a : ℕ) (hlo : 125 ≤ a) (hhi : a ≤ 149) :
    1 < 4 * a + 1 → ¬ Nat.Prime (4 * a + 1) → ∃ x y z : ℕ, 16 * a + 5 = x ^ 2 + y ^ 2 + z ^ 4 := by
  interval_cases a
  · intro h0 h1; exact ⟨18, 41, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 44, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 44, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨7, 42, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨16, 42, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 46, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 46, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨18, 23, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨7, 46, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨0, 46, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 47, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 47, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 47, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 31, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨10, 47, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 48, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨15, 46, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, 48, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_150 (a : ℕ) (hlo : 150 ≤ a) (hhi : a ≤ 174) :
    1 < 4 * a + 1 → ¬ Nat.Prime (4 * a + 1) → ∃ x y z : ℕ, 16 * a + 5 = x ^ 2 + y ^ 2 + z ^ 4 := by
  interval_cases a
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, 49, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 49, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨10, 48, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 50, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 50, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨18, 47, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨7, 50, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨0, 50, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 50, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨18, 48, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, 49, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨15, 34, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨0, 18, 7, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 52, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 50, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨24, 46, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 52, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_175 (a : ℕ) (hlo : 175 ≤ a) (hhi : a ≤ 199) :
    1 < 4 * a + 1 → ¬ Nat.Prime (4 * a + 1) → ∃ x y z : ℕ, 16 * a + 5 = x ^ 2 + y ^ 2 + z ^ 4 := by
  interval_cases a
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 52, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 39, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨22, 48, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨0, 22, 7, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 22, 7, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 54, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨22, 47, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨7, 54, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨7, 54, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨0, 54, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 54, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 55, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨7, 42, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨0, 50, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 56, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨15, 54, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 56, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_200 (a : ℕ) (hlo : 200 ≤ a) (hhi : a ≤ 224) :
    1 < 4 * a + 1 → ¬ Nat.Prime (4 * a + 1) → ∃ x y z : ℕ, 16 * a + 5 = x ^ 2 + y ^ 2 + z ^ 4 := by
  interval_cases a
  · intro h0 h1; exact ⟨17, 54, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 56, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, 57, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 57, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 57, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, 52, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨10, 57, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 58, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 58, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨20, 54, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨0, 58, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 58, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨14, 55, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨9, 46, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 57, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 54, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 34, 7, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨15, 58, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_225 (a : ℕ) (hlo : 225 ≤ a) (hhi : a ≤ 249) :
    1 < 4 * a + 1 → ¬ Nat.Prime (4 * a + 1) → ∃ x y z : ℕ, 16 * a + 5 = x ^ 2 + y ^ 2 + z ^ 4 := by
  interval_cases a
  · intro h0 h1; exact ⟨2, 60, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 58, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 60, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨17, 58, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨7, 58, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 60, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 49, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, 49, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨10, 60, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨6, 56, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨18, 57, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1, 62, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 62, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨14, 60, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨7, 62, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨0, 62, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨4, 62, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨14, 56, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨2, 63, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ a : ℕ, a ≤ 249 → 1 < 4 * a + 1 → ¬ Nat.Prime (4 * a + 1) → ∃ x y z : ℕ, 16 * a + 5 = x ^ 2 + y ^ 2 + z ^ 4

def H2 : Prop := ∀ a : ℕ, 249 < a → 1 < 4 * a + 1 → ¬ Nat.Prime (4 * a + 1) → ∃ x y z : ℕ, 16 * a + 5 = x ^ 2 + y ^ 2 + z ^ 4

theorem H1_holds : H1 := by
  intro a hhi h0 h1
  rcases Nat.lt_or_ge a 25 with g24 | g24
  · exact block_0 a (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge a 50 with g49 | g49
  · exact block_25 a (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge a 75 with g74 | g74
  · exact block_50 a (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge a 100 with g99 | g99
  · exact block_75 a (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge a 125 with g124 | g124
  · exact block_100 a (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge a 150 with g149 | g149
  · exact block_125 a (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge a 175 with g174 | g174
  · exact block_150 a (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge a 200 with g199 | g199
  · exact block_175 a (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge a 225 with g224 | g224
  · exact block_200 a (by omega) (by omega) h0 h1
  exact block_225 a (by omega) (by omega) h0 h1

theorem main : H1 → H2 → OMA.R_mo_446506_R1.H2 := by
  intro hA hB a s0 s1
  by_cases hle : a ≤ 249
  · exact hA a hle s0 s1
  · exact hB a (by omega) s0 s1

end OMA.R_mo_446506_R1_H2_R1
