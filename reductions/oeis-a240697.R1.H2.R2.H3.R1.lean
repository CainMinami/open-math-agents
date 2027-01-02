import OMAReductions.R_oeis_a240697_R1_H2_R2
import Mathlib

/-! Threshold split of H3 of oeis-a240697.R1.H2.R2 at k = 500047 with explicit witnesses. -/

namespace OMA.R_oeis_a240697_R1_H2_R2_H3_R1

open OMA.S_oeis_a240697

private theorem block_499998 (k : ℕ) (hlo : 499998 ≤ k) (hhi : k ≤ 500022) :
    k.Prime → (k+6).Prime → ∃ d : ℕ, 0 < d ∧ d < k ∧ (k-d).Prime ∧ (k-d+6).Prime ∧ (k+d).Prime ∧ (k+d+6).Prime := by
  interval_cases k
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
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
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
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_500023 (k : ℕ) (hlo : 500023 ≤ k) (hhi : k ≤ 500047) :
    k.Prime → (k+6).Prime → ∃ d : ℕ, 0 < d ∧ d < k ∧ (k-d).Prime ∧ (k-d+6).Prime ∧ (k+d).Prime ∧ (k+d+6).Prime := by
  interval_cases k
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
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
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ k : ℕ, 499997 < k → k ≤ 500047 → k.Prime → (k+6).Prime → ∃ d : ℕ, 0 < d ∧ d < k ∧ (k-d).Prime ∧ (k-d+6).Prime ∧ (k+d).Prime ∧ (k+d+6).Prime

def H2 : Prop := ∀ k : ℕ, 500047 < k → k.Prime → (k+6).Prime → ∃ d : ℕ, 0 < d ∧ d < k ∧ (k-d).Prime ∧ (k-d+6).Prime ∧ (k+d).Prime ∧ (k+d+6).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1
  rcases Nat.lt_or_ge k 500023 with g500022 | g500022
  · exact block_499998 k (by omega) (by omega) h0 h1
  exact block_500023 k (by omega) (by omega) h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a240697_R1_H2_R2.H3 := by
  intro hA hB k hlo h0 h1
  by_cases hle : k ≤ 500047
  · exact hA k (by omega) hle h0 h1
  · exact hB k (by omega) h0 h1

end OMA.R_oeis_a240697_R1_H2_R2_H3_R1
