import OMAReductions.R_OeisA34693_exists_k_stronger_R3_H1_R1
import Mathlib

/-! Threshold split of H2 of OeisA34693.exists_k_stronger.R3.H1.R1 at n = 330 with explicit witnesses. -/

namespace OMA.R_OeisA34693_exists_k_stronger_R3_H1_R1_H2_R1


private theorem block_181 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 205) :
    n ≤ 10 ^ 9 → ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  interval_cases n
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨3, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨7, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨8, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨5, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨18, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨8, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨3, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨12, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩

private theorem block_206 (n : ℕ) (hlo : 206 ≤ n) (hhi : n ≤ 230) :
    n ≤ 10 ^ 9 → ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  interval_cases n
  · intro h0; exact ⟨3, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨10, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨5, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨3, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨5, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨3, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨12, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨8, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨24, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨12, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩

private theorem block_231 (n : ℕ) (hlo : 231 ≤ n) (hhi : n ≤ 255) :
    n ≤ 10 ^ 9 → ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  interval_cases n
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨3, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨3, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨3, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨3, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨3, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩

private theorem block_256 (n : ℕ) (hlo : 256 ≤ n) (hhi : n ≤ 280) :
    n ≤ 10 ^ 9 → ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  interval_cases n
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨10, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨5, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨8, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨5, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨3, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨12, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩

private theorem block_281 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 305) :
    n ≤ 10 ^ 9 → ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  interval_cases n
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨3, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨12, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨5, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨3, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨10, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨3, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩

private theorem block_306 (n : ℕ) (hlo : 306 ≤ n) (hhi : n ≤ 330) :
    n ≤ 10 ^ 9 → ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  interval_cases n
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨6, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨5, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨26, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨10, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨3, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨4, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨8, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨7, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨2, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · intro h0; exact ⟨1, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩

def H1 : Prop := ∀ n : ℕ, 180 < n → n ≤ 330 → n ≤ 10 ^ 9 → ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime

def H2 : Prop := ∀ n : ℕ, 330 < n → n ≤ 10 ^ 9 → ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  rcases Nat.lt_or_ge n 206 with g205 | g205
  · exact block_181 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 231 with g230 | g230
  · exact block_206 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 256 with g255 | g255
  · exact block_231 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 281 with g280 | g280
  · exact block_256 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 306 with g305 | g305
  · exact block_281 n (by omega) (by omega) h0
  exact block_306 n (by omega) (by omega) h0

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_stronger_R3_H1_R1.H2 := by
  intro h1 h2 n hlo h0
  by_cases hle : n ≤ 330
  · exact h1 n (by omega) hle h0
  · exact h2 n (by omega) h0

end OMA.R_OeisA34693_exists_k_stronger_R3_H1_R1_H2_R1
