import OMAReductions.R_OeisA262824_conjecture_4_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of OeisA262824.conjecture_4.R1.H2.R1.H2.R1 at n = 5599 with explicit witnesses. -/

namespace OMA.R_OeisA262824_conjecture_4_R1_H2_R1_H2_R1_H2_R1


private theorem block_5450 (n : ℕ) (hlo : 5450 ≤ n) (hhi : n ≤ 5474) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := by
  interval_cases n
  · exact ⟨69, 7, 5, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨71, 4, 5, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 3, 0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨69, 0, 7, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 5, 0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨69, 2, 7, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 5, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 0, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 1, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 5, 3, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 5, 0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 3, 5, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 5, 1, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 0, 4, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 1, 4, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 2, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨70, 4, 2, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 3, 5, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 3, 2, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨68, 7, 2, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 5, 2, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 2, 4, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 4, 4, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨71, 0, 6, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨71, 1, 6, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_5475 (n : ℕ) (hlo : 5475 ≤ n) (hhi : n ≤ 5499) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := by
  interval_cases n
  · exact ⟨61, 6, 1, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 0, 0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 1, 0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 0, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 1, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨71, 1, 6, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨71, 2, 6, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 0, 0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 1, 0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 2, 0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 1, 1, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 2, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨71, 2, 6, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨59, 7, 4, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 4, 0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 2, 0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 4, 1, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 0, 2, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 1, 2, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨37, 5, 5, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨68, 7, 6, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 6, 0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨69, 0, 5, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 4, 5, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 1, 2, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_5500 (n : ℕ) (hlo : 5500 ≤ n) (hhi : n ≤ 5524) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := by
  interval_cases n
  · exact ⟨74, 2, 2, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨60, 9, 7, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨52, 14, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 3, 0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 4, 5, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 3, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 2, 2, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨71, 6, 5, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 5, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 3, 0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨61, 5, 4, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨69, 4, 7, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨71, 7, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨71, 6, 5, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 5, 3, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨70, 1, 4, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨62, 2, 4, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨69, 4, 7, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨67, 7, 7, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 3, 2, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨36, 16, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 4, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨70, 2, 4, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨69, 8, 5, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨67, 7, 7, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_5525 (n : ℕ) (hlo : 5525 ≤ n) (hhi : n ≤ 5549) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := by
  interval_cases n
  · exact ⟨74, 3, 2, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨68, 6, 7, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 7, 0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 6, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 7, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 0, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 1, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨68, 6, 7, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 7, 0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 6, 4, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 7, 1, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨69, 7, 6, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨71, 4, 6, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 2, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨38, 7, 1, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 4, 0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨70, 3, 4, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 4, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 7, 2, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 2, 3, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 6, 0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 4, 0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 6, 1, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨70, 6, 6, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 7, 2, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_5550 (n : ℕ) (hlo : 5550 ≤ n) (hhi : n ≤ 5574) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := by
  interval_cases n
  · exact ⟨73, 5, 0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 6, 0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 5, 1, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 6, 1, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨70, 6, 6, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨66, 3, 7, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 4, 2, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 3, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨41, 5, 1, 5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 5, 5, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨63, 1, 3, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 6, 2, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 4, 2, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 3, 3, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨7, 3, 14, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 5, 5, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 5, 2, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 6, 2, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨67, 7, 5, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨71, 0, 6, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨71, 1, 6, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨63, 4, 1, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨69, 5, 7, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 1, 0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 0, 1, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_5575 (n : ℕ) (hlo : 5575 ≤ n) (hhi : n ≤ 5599) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := by
  interval_cases n
  · exact ⟨74, 1, 1, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨68, 6, 5, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨71, 2, 6, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨69, 5, 7, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 0, 5, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 1, 5, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨72, 7, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 5, 4, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨56, 13, 5, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨20, 12, 12, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 0, 5, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨70, 0, 7, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨70, 1, 7, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 5, 4, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 1, 2, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨69, 7, 0, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨71, 4, 0, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨70, 0, 7, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨70, 1, 7, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨70, 2, 7, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨60, 3, 6, 4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨74, 2, 2, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨62, 9, 8, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨71, 5, 6, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨73, 6, 3, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

def H1 : Prop := ∀ n : ℕ, 5449 < n → n ≤ 5599 → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4

def H2 : Prop := ∀ n : ℕ, 5599 < n → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4

theorem H1_holds : H1 := by
  intro n hlo hhi
  rcases Nat.lt_or_ge n 5475 with g5474 | g5474
  · exact block_5450 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5500 with g5499 | g5499
  · exact block_5475 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5525 with g5524 | g5524
  · exact block_5500 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5550 with g5549 | g5549
  · exact block_5525 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5575 with g5574 | g5574
  · exact block_5550 n (by omega) (by omega)
  exact block_5575 n (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_4_R1_H2_R1_H2_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 5599
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_OeisA262824_conjecture_4_R1_H2_R1_H2_R1_H2_R1
