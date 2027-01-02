import OMAReductions.R_OeisA262824_conjecture_3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of OeisA262824.conjecture_3.R1.H2.R1.H2.R1.H2.R1 at n = 8600 with explicit witnesses. -/

namespace OMA.R_OeisA262824_conjecture_3_R1_H2_R1_H2_R1_H2_R1_H2_R1


private theorem block_8451 (n : ℕ) (hlo : 8451 ≤ n) (hhi : n ≤ 8475) :
    4999 < n → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := by
  interval_cases n
  · intro h0; exact ⟨16, 0, 16, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨85, 3, 6, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨88, 6, 5, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 5, 0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨87, 4, 3, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 5, 1, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨88, 3, 7, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 1, 4, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 7, 2, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 5, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 4, 3, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 7, 2, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 5, 3, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 0, 0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 1, 0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 0, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 1, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 1, 0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 0, 1, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 1, 1, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨87, 6, 7, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 2, 0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 4, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 2, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 5, 5, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_8476 (n : ℕ) (hlo : 8476 ≤ n) (hhi : n ≤ 8500) :
    4999 < n → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := by
  interval_cases n
  · intro h0; exact ⟨91, 4, 4, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 2, 1, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨89, 5, 6, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨88, 1, 7, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 0, 2, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 1, 2, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨62, 4, 7, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 0, 2, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 1, 2, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨32, 2, 5, 7, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨88, 2, 7, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨34, 0, 4, 7, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 2, 2, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨85, 4, 6, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨81, 0, 3, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 3, 0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 6, 4, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 3, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨88, 4, 7, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨66, 1, 5, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 3, 1, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 6, 0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨87, 0, 7, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 6, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 6, 0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_8501 (n : ℕ) (hlo : 8501 ≤ n) (hhi : n ≤ 8525) :
    4999 < n → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := by
  interval_cases n
  · intro h0; exact ⟨36, 0, 1, 7, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 6, 1, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨29, 3, 6, 7, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨67, 5, 1, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨88, 3, 7, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨87, 2, 7, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 3, 2, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 5, 3, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨89, 7, 1, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 3, 2, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨84, 1, 7, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 0, 0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 6, 2, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨89, 7, 5, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 1, 1, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 6, 2, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨89, 7, 5, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 0, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 1, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 2, 0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 0, 3, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 1, 3, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 5, 5, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 0, 0, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 1, 0, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_8526 (n : ℕ) (hlo : 8526 ≤ n) (hhi : n ≤ 8550) :
    4999 < n → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := by
  interval_cases n
  · intro h0; exact ⟨92, 2, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 1, 1, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 4, 0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 2, 3, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 4, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 0, 5, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 0, 6, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 1, 6, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 5, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 0, 6, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 1, 6, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 5, 4, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨34, 5, 3, 7, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 2, 5, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 2, 6, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 3, 1, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 2, 5, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 2, 6, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 4, 2, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 3, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨65, 1, 6, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 4, 2, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 3, 3, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨79, 1, 6, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨85, 5, 6, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_8551 (n : ℕ) (hlo : 8551 ≤ n) (hhi : n ≤ 8575) :
    4999 < n → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := by
  interval_cases n
  · intro h0; exact ⟨91, 6, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨80, 3, 5, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 3, 1, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 6, 3, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨88, 5, 7, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨79, 2, 6, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨35, 1, 4, 7, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 3, 5, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 3, 6, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨69, 7, 12, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 3, 5, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 3, 6, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨81, 5, 1, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨81, 0, 4, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨81, 1, 4, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 6, 5, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 1, 3, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨33, 9, 15, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨89, 6, 6, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨63, 3, 7, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 7, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨89, 6, 6, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨37, 1, 0, 7, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 7, 4, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 6, 2, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_8576 (n : ℕ) (hlo : 8576 ≤ n) (hhi : n ≤ 8600) :
    4999 < n → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := by
  interval_cases n
  · intro h0; exact ⟨92, 4, 0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨81, 5, 2, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 4, 1, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 0, 5, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 0, 6, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 1, 6, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 4, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨35, 3, 4, 7, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨65, 7, 4, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 4, 3, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 2, 3, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 2, 5, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 2, 6, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 5, 0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 4, 1, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 5, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 0, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 1, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 5, 1, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨91, 4, 5, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 4, 6, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨89, 1, 6, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨87, 7, 7, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨90, 4, 6, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact ⟨92, 2, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

def H1 : Prop := ∀ n : ℕ, 8450 < n → n ≤ 8600 → 4999 < n → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4

def H2 : Prop := ∀ n : ℕ, 8600 < n → 4999 < n → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  rcases Nat.lt_or_ge n 8476 with g8475 | g8475
  · exact block_8451 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 8501 with g8500 | g8500
  · exact block_8476 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 8526 with g8525 | g8525
  · exact block_8501 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 8551 with g8550 | g8550
  · exact block_8526 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 8576 with g8575 | g8575
  · exact block_8551 n (by omega) (by omega) h0
  exact block_8576 n (by omega) (by omega) h0

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB n hlo h0
  by_cases hle : n ≤ 8600
  · exact hA n (by omega) hle h0
  · exact hB n (by omega) h0

end OMA.R_OeisA262824_conjecture_3_R1_H2_R1_H2_R1_H2_R1_H2_R1
