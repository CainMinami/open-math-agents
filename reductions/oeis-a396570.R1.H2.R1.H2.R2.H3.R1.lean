import OMAReductions.R_oeis_a396570_R1_H2_R1_H2_R2
import Mathlib

/-! Threshold split of H3 of oeis-a396570.R1.H2.R1.H2.R2 at k = 83383 with explicit witnesses. -/

namespace OMA.R_oeis_a396570_R1_H2_R1_H2_R2_H3_R1

open OMA.S_oeis_a396570

private theorem block_83334 (k : ℕ) (hlo : 83334 ≤ k) (hhi : k ≤ 83358) :
    (6*k-1).Prime → (6*k+1).Prime → ∃ d : ℕ, 0 < d ∧ d < k ∧ ((6*(k-d)-1).Prime ∧ (6*(k-d)+1).Prime) ∧ ((6*(k+d)-1).Prime ∧ (6*(k+d)+1).Prime) := by
  interval_cases k
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨265, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_83359 (k : ℕ) (hlo : 83359 ≤ k) (hhi : k ≤ 83383) :
    (6*k-1).Prime → (6*k+1).Prime → ∃ d : ℕ, 0 < d ∧ d < k ∧ ((6*(k-d)-1).Prime ∧ (6*(k-d)+1).Prime) ∧ ((6*(k+d)-1).Prime ∧ (6*(k+d)+1).Prime) := by
  interval_cases k
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨770, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨770, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact ⟨1140, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ k : ℕ, 83333 < k → k ≤ 83383 → (6*k-1).Prime → (6*k+1).Prime → ∃ d : ℕ, 0 < d ∧ d < k ∧ ((6*(k-d)-1).Prime ∧ (6*(k-d)+1).Prime) ∧ ((6*(k+d)-1).Prime ∧ (6*(k+d)+1).Prime)

def H2 : Prop := ∀ k : ℕ, 83383 < k → (6*k-1).Prime → (6*k+1).Prime → ∃ d : ℕ, 0 < d ∧ d < k ∧ ((6*(k-d)-1).Prime ∧ (6*(k-d)+1).Prime) ∧ ((6*(k+d)-1).Prime ∧ (6*(k+d)+1).Prime)

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1
  rcases Nat.lt_or_ge k 83359 with g83358 | g83358
  · exact block_83334 k (by omega) (by omega) h0 h1
  exact block_83359 k (by omega) (by omega) h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a396570_R1_H2_R1_H2_R2.H3 := by
  intro hA hB k hlo h0 h1
  by_cases hle : k ≤ 83383
  · exact hA k (by omega) hle h0 h1
  · exact hB k (by omega) h0 h1

end OMA.R_oeis_a396570_R1_H2_R1_H2_R2_H3_R1
