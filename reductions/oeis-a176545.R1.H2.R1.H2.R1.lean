import OMAReductions.R_oeis_a176545_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a176545.R1.H2.R1 at k = 136; each Mersenne number in range has an explicit divisor. -/

namespace OMA.R_oeis_a176545_R1_H2_R1_H2_R1


private theorem comp (p d : ℕ) (hd : 1 < d) (h : 2 ^ p % d = 1) (hlt : d < 2 ^ p - 1) : ¬ (2 ^ p - 1).Prime := by
  intro hp
  have hdvd : d ∣ 2 ^ p - 1 := by
    have e := Nat.div_add_mod (2 ^ p) d
    rw [h] at e
    exact ⟨2 ^ p / d, by omega⟩
  rcases (Nat.dvd_prime hp).1 hdvd with r | r <;> omega

def H1 : Prop := ∀ k : ℕ, 100 < k → k ≤ 136 → k % 2 = 1 → (2 * k ^ 2 + 14 * k + 5).Prime → ¬ (2 ^ (2 * k ^ 2 + 14 * k + 5) - 1).Prime

def H2 : Prop := ∀ k : ℕ, 136 < k → k % 2 = 1 → (2 * k ^ 2 + 14 * k + 5).Prime → ¬ (2 ^ (2 * k ^ 2 + 14 * k + 5) - 1).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1
  interval_cases k
  · exact comp _ 12219761 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact comp _ 2495807 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact comp _ 46213759 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a176545_R1_H2_R1.H2 := by
  intro hA hB k hlo h0 h1
  by_cases hle : k ≤ 136
  · exact hA k (by omega) hle h0 h1
  · exact hB k (by omega) h0 h1

end OMA.R_oeis_a176545_R1_H2_R1_H2_R1
