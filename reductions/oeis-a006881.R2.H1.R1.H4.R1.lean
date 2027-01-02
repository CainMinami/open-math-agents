import OMAReductions.R_oeis_a006881_R2_H1_R1
import Mathlib

/-! Threshold split of H4 of oeis-a006881.R2.H1.R1 at m = 100000050 with explicit witnesses. -/

namespace OMA.R_oeis_a006881_R2_H1_R1_H4_R1


private theorem block_100000001 (m : ℕ) (hlo : 100000001 ≤ m) (hhi : m ≤ 100000025) :
    m % 6 = 4 → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 11).Prime → ¬ (m - 17).Prime → ¬ (m - 23).Prime → ¬ (m - 29).Prime → ¬ (m - 41).Prime → ¬ (m - 47).Prime → ¬ (m - 53).Prime → ¬ (m - 59).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ m = q + r := by
  interval_cases m
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_100000026 (m : ℕ) (hlo : 100000026 ≤ m) (hhi : m ≤ 100000050) :
    m % 6 = 4 → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 11).Prime → ¬ (m - 17).Prime → ¬ (m - 23).Prime → ¬ (m - 29).Prime → ¬ (m - 41).Prime → ¬ (m - 47).Prime → ¬ (m - 53).Prime → ¬ (m - 59).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ m = q + r := by
  interval_cases m
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h5 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h6 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ m : ℕ, 100000000 < m → m ≤ 100000050 → m % 6 = 4 → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 11).Prime → ¬ (m - 17).Prime → ¬ (m - 23).Prime → ¬ (m - 29).Prime → ¬ (m - 41).Prime → ¬ (m - 47).Prime → ¬ (m - 53).Prime → ¬ (m - 59).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ m = q + r

def H2 : Prop := ∀ m : ℕ, 100000050 < m → m % 6 = 4 → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 11).Prime → ¬ (m - 17).Prime → ¬ (m - 23).Prime → ¬ (m - 29).Prime → ¬ (m - 41).Prime → ¬ (m - 47).Prime → ¬ (m - 53).Prime → ¬ (m - 59).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ m = q + r

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rcases Nat.lt_or_ge m 100000026 with g100000025 | g100000025
  · exact block_100000001 m (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact block_100000026 m (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

theorem main : H1 → H2 → OMA.R_oeis_a006881_R2_H1_R1.H4 := by
  intro hA hB m hlo h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  by_cases hle : m ≤ 100000050
  · exact hA m (by omega) hle h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · exact hB m (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

end OMA.R_oeis_a006881_R2_H1_R1_H4_R1
