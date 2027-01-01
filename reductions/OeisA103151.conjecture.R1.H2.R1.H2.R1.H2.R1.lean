import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-! H2 of OeisA103151.conjecture.R1.H2.R1.H2.R1: explicit witnesses for k up to 249. -/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R1_H2_R1

open OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R1
open OeisA103151

private theorem block_0 (k : ℕ) (hlo : 0 ≤ k) (hhi : k ≤ 24) :
    k % 5 ≠ 2 → ¬ (12 * k + 5).Prime → ¬ (12 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ x y i j : ℕ, 1 ≤ i ∧ i < 5 ∧ j < 5 ∧ j ≠ 2 ∧ 5 * (x + y) + i + j = k ∧ (30 * x + 6 * i + 5).Prime ∧ (60 * y + 12 * j + 1).Prime := by
  interval_cases k
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_25 (k : ℕ) (hlo : 25 ≤ k) (hhi : k ≤ 49) :
    k % 5 ≠ 2 → ¬ (12 * k + 5).Prime → ¬ (12 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ x y i j : ℕ, 1 ≤ i ∧ i < 5 ∧ j < 5 ∧ j ≠ 2 ∧ 5 * (x + y) + i + j = k ∧ (30 * x + 6 * i + 5).Prime ∧ (60 * y + 12 * j + 1).Prime := by
  interval_cases k
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨0, 7, 3, 3, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_50 (k : ℕ) (hlo : 50 ≤ k) (hhi : k ≤ 74) :
    k % 5 ≠ 2 → ¬ (12 * k + 5).Prime → ¬ (12 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ x y i j : ℕ, 1 ≤ i ∧ i < 5 ∧ j < 5 ∧ j ≠ 2 ∧ 5 * (x + y) + i + j = k ∧ (30 * x + 6 * i + 5).Prime ∧ (60 * y + 12 * j + 1).Prime := by
  interval_cases k
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)

private theorem block_75 (k : ℕ) (hlo : 75 ≤ k) (hhi : k ≤ 99) :
    k % 5 ≠ 2 → ¬ (12 * k + 5).Prime → ¬ (12 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ x y i j : ℕ, 1 ≤ i ∧ i < 5 ∧ j < 5 ∧ j ≠ 2 ∧ 5 * (x + y) + i + j = k ∧ (30 * x + 6 * i + 5).Prime ∧ (60 * y + 12 * j + 1).Prime := by
  interval_cases k
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨7, 7, 3, 3, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨0, 17, 1, 4, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_100 (k : ℕ) (hlo : 100 ≤ k) (hhi : k ≤ 124) :
    k % 5 ≠ 2 → ¬ (12 * k + 5).Prime → ¬ (12 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ x y i j : ℕ, 1 ≤ i ∧ i < 5 ∧ j < 5 ∧ j ≠ 2 ∧ 5 * (x + y) + i + j = k ∧ (30 * x + 6 * i + 5).Prime ∧ (60 * y + 12 * j + 1).Prime := by
  interval_cases k
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨0, 20, 1, 4, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨0, 21, 3, 3, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨0, 23, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨0, 23, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_125 (k : ℕ) (hlo : 125 ≤ k) (hhi : k ≤ 149) :
    k % 5 ≠ 2 → ¬ (12 * k + 5).Prime → ¬ (12 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ x y i j : ℕ, 1 ≤ i ∧ i < 5 ∧ j < 5 ∧ j ≠ 2 ∧ 5 * (x + y) + i + j = k ∧ (30 * x + 6 * i + 5).Prime ∧ (60 * y + 12 * j + 1).Prime := by
  interval_cases k
  · intro h0 h1 h2 h3; exact ⟨1, 23, 1, 4, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact ⟨1, 23, 2, 4, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨1, 23, 4, 4, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨2, 23, 1, 4, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact ⟨3, 23, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)

private theorem block_150 (k : ℕ) (hlo : 150 ≤ k) (hhi : k ≤ 174) :
    k % 5 ≠ 2 → ¬ (12 * k + 5).Prime → ¬ (12 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ x y i j : ℕ, 1 ≤ i ∧ i < 5 ∧ j < 5 ∧ j ≠ 2 ∧ 5 * (x + y) + i + j = k ∧ (30 * x + 6 * i + 5).Prime ∧ (60 * y + 12 * j + 1).Prime := by
  interval_cases k
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨6, 23, 2, 4, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨7, 23, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact ⟨7, 23, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨8, 23, 1, 4, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨9, 23, 1, 4, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)

private theorem block_175 (k : ℕ) (hlo : 175 ≤ k) (hhi : k ≤ 199) :
    k % 5 ≠ 2 → ¬ (12 * k + 5).Prime → ¬ (12 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ x y i j : ℕ, 1 ≤ i ∧ i < 5 ∧ j < 5 ∧ j ≠ 2 ∧ 5 * (x + y) + i + j = k ∧ (30 * x + 6 * i + 5).Prime ∧ (60 * y + 12 * j + 1).Prime := by
  interval_cases k
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨13, 23, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨13, 23, 4, 4, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨14, 23, 4, 4, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_200 (k : ℕ) (hlo : 200 ≤ k) (hhi : k ≤ 224) :
    k % 5 ≠ 2 → ¬ (12 * k + 5).Prime → ¬ (12 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ x y i j : ℕ, 1 ≤ i ∧ i < 5 ∧ j < 5 ∧ j ≠ 2 ∧ 5 * (x + y) + i + j = k ∧ (30 * x + 6 * i + 5).Prime ∧ (60 * y + 12 * j + 1).Prime := by
  interval_cases k
  · intro h0 h1 h2 h3; exact ⟨16, 23, 1, 4, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨18, 23, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact ⟨18, 23, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨18, 23, 2, 4, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_225 (k : ℕ) (hlo : 225 ≤ k) (hhi : k ≤ 249) :
    k % 5 ≠ 2 → ¬ (12 * k + 5).Prime → ¬ (12 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ x y i j : ℕ, 1 ≤ i ∧ i < 5 ∧ j < 5 ∧ j ≠ 2 ∧ 5 * (x + y) + i + j = k ∧ (30 * x + 6 * i + 5).Prime ∧ (60 * y + 12 * j + 1).Prime := by
  interval_cases k
  · intro h0 h1 h2 h3; exact ⟨21, 23, 1, 4, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨0, 45, 1, 4, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨23, 23, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨0, 48, 1, 3, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact ⟨0, 48, 2, 3, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ k : ℕ, k ≤ 249 → k % 5 ≠ 2 → ¬ (12 * k + 5).Prime → ¬ (12 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ x y i j : ℕ, 1 ≤ i ∧ i < 5 ∧ j < 5 ∧ j ≠ 2 ∧ 5 * (x + y) + i + j = k ∧ (30 * x + 6 * i + 5).Prime ∧ (60 * y + 12 * j + 1).Prime

def H2 : Prop := ∀ k : ℕ, 249 < k → k % 5 ≠ 2 → ¬ (12 * k + 5).Prime → ¬ (12 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ x y i j : ℕ, 1 ≤ i ∧ i < 5 ∧ j < 5 ∧ j ≠ 2 ∧ 5 * (x + y) + i + j = k ∧ (30 * x + 6 * i + 5).Prime ∧ (60 * y + 12 * j + 1).Prime

theorem H1_holds : H1 := by
  intro k hhi h0 h1 h2 h3
  rcases Nat.lt_or_ge k 25 with g24 | g24
  · exact block_0 k (by omega) (by omega) h0 h1 h2 h3
  rcases Nat.lt_or_ge k 50 with g49 | g49
  · exact block_25 k (by omega) (by omega) h0 h1 h2 h3
  rcases Nat.lt_or_ge k 75 with g74 | g74
  · exact block_50 k (by omega) (by omega) h0 h1 h2 h3
  rcases Nat.lt_or_ge k 100 with g99 | g99
  · exact block_75 k (by omega) (by omega) h0 h1 h2 h3
  rcases Nat.lt_or_ge k 125 with g124 | g124
  · exact block_100 k (by omega) (by omega) h0 h1 h2 h3
  rcases Nat.lt_or_ge k 150 with g149 | g149
  · exact block_125 k (by omega) (by omega) h0 h1 h2 h3
  rcases Nat.lt_or_ge k 175 with g174 | g174
  · exact block_150 k (by omega) (by omega) h0 h1 h2 h3
  rcases Nat.lt_or_ge k 200 with g199 | g199
  · exact block_175 k (by omega) (by omega) h0 h1 h2 h3
  rcases Nat.lt_or_ge k 225 with g224 | g224
  · exact block_200 k (by omega) (by omega) h0 h1 h2 h3
  exact block_225 k (by omega) (by omega) h0 h1 h2 h3

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro hA hB k s0 s1 s2 s3
  by_cases hle : k ≤ 249
  · exact hA k hle s0 s1 s2 s3
  · exact hB k (by omega) s0 s1 s2 s3

end OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R1_H2_R1
