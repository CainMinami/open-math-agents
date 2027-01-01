import OMAReductions.R_oeis_a176549_R1_H1_R1
import Mathlib

/-! Threshold split of H2 of oeis-a176549.R1.H1.R1 at m = 322; each Mersenne number in range has an explicit divisor. -/

namespace OMA.R_oeis_a176549_R1_H1_R1_H2_R1


private theorem comp (p d : ℕ) (hd : 1 < d) (h : 2 ^ p % d = 1) (hlt : d < 2 ^ p - 1) : ¬ (2 ^ p - 1).Prime := by
  intro hp
  have hdvd : d ∣ 2 ^ p - 1 := by
    have e := Nat.div_add_mod (2 ^ p) d
    rw [h] at e
    exact ⟨2 ^ p / d, by omega⟩
  rcases (Nat.dvd_prime hp).1 hdvd with r | r <;> omega

def H1 : Prop := ∀ m : ℕ, 308 < m → m ≤ 322 → (m % 4 = 0 ∨ m % 4 = 3) → m % 7 ≠ 3 → m % 19 ≠ 4 → m % 19 ≠ 14 → (18 * m ^ 2 + 18 * m + 1).Prime → ¬ (2 ^ (18 * m ^ 2 + 18 * m + 1) - 1).Prime

def H2 : Prop := ∀ m : ℕ, 322 < m → (m % 4 = 0 ∨ m % 4 = 3) → m % 7 ≠ 3 → m % 19 ≠ 4 → m % 19 ≠ 14 → (18 * m ^ 2 + 18 * m + 1).Prime → ¬ (2 ^ (18 * m ^ 2 + 18 * m + 1) - 1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1 h2 h3 h4
  interval_cases m
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num ; done) | decide +kernel)
  · exact comp _ 1667369726951 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h4 (by first | (norm_num ; done) | decide +kernel)
  · exact comp _ 10818583 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h4 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h4 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num ; done) | decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a176549_R1_H1_R1.H2 := by
  intro hA hB m hlo h0 h1 h2 h3 h4
  by_cases hle : m ≤ 322
  · exact hA m (by omega) hle h0 h1 h2 h3 h4
  · exact hB m (by omega) h0 h1 h2 h3 h4

end OMA.R_oeis_a176549_R1_H1_R1_H2_R1
