import OMAReductions.R_oeis_a341861_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a341861.R1.H2.R1.H2.R1.H2.R1 at p = 1125 with explicit witnesses. -/

namespace OMA.R_oeis_a341861_R1_H2_R1_H2_R1_H2_R1_H2_R1


private theorem block_1051 (p : ℕ) (hlo : 1051 ≤ p) (hhi : p ≤ 1075) :
    p.Prime → 3 ≤ p → ∃ k : ℕ, 1 ≤ k ∧ (2 * k * p + 1).Prime ∧ 2 * k * p + 1 < p ^ 2 := by
  interval_cases p
  · intro h0 h1; exact ⟨6, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1076 (p : ℕ) (hlo : 1076 ≤ p) (hhi : p ≤ 1100) :
    p.Prime → 3 ≤ p → ∃ k : ℕ, 1 ≤ k ∧ (2 * k * p + 1).Prime ∧ 2 * k * p + 1 < p ^ 2 := by
  interval_cases p
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1101 (p : ℕ) (hlo : 1101 ≤ p) (hhi : p ≤ 1125) :
    p.Prime → 3 ≤ p → ∃ k : ℕ, 1 ≤ k ∧ (2 * k * p + 1).Prime ∧ 2 * k * p + 1 < p ^ 2 := by
  interval_cases p
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨6, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ p : ℕ, 1050 < p → p ≤ 1125 → p.Prime → 3 ≤ p → ∃ k : ℕ, 1 ≤ k ∧ (2 * k * p + 1).Prime ∧ 2 * k * p + 1 < p ^ 2

def H2 : Prop := ∀ p : ℕ, 1125 < p → p.Prime → 3 ≤ p → ∃ k : ℕ, 1 ≤ k ∧ (2 * k * p + 1).Prime ∧ 2 * k * p + 1 < p ^ 2

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1
  rcases Nat.lt_or_ge p 1076 with g1075 | g1075
  · exact block_1051 p (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge p 1101 with g1100 | g1100
  · exact block_1076 p (by omega) (by omega) h0 h1
  exact block_1101 p (by omega) (by omega) h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a341861_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB p hlo h0 h1
  by_cases hle : p ≤ 1125
  · exact hA p (by omega) hle h0 h1
  · exact hB p (by omega) h0 h1

end OMA.R_oeis_a341861_R1_H2_R1_H2_R1_H2_R1_H2_R1
