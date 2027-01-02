import OMAReductions.R_oeis_a217500_R2_H1_R1
import Mathlib

/-! Threshold split of H2 of oeis-a217500.R2.H1.R1 at n = 391; each Mersenne number in range has an explicit divisor. -/

namespace OMA.R_oeis_a217500_R2_H1_R1_H2_R1

open OMA.S_oeis_a217500

private theorem comp (p d : ℕ) (hd : 1 < d) (h : 2 ^ p % d = 1) (hlt : d < 2 ^ p - 1) : ¬ (2 ^ p - 1).Prime := by
  intro hp
  have hdvd : d ∣ 2 ^ p - 1 := by
    have e := Nat.div_add_mod (2 ^ p) d
    rw [h] at e
    exact ⟨2 ^ p / d, by omega⟩
  rcases (Nat.dvd_prime hp).1 hdvd with r | r <;> omega

def H1 : Prop := ∀ n : ℕ, 351 < n → n ≤ 391 → (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime → f n % 8 = 3 → ¬ (2 ^ f n - 1).Prime

def H2 : Prop := ∀ n : ℕ, 391 < n → (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime → f n % 8 = 3 → ¬ (2 ^ f n - 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3
  interval_cases n
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact comp _ 14607889 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a217500_R2_H1_R1.H2 := by
  intro hA hB n hlo h0 h1 h2 h3
  by_cases hle : n ≤ 391
  · exact hA n (by omega) hle h0 h1 h2 h3
  · exact hB n (by omega) h0 h1 h2 h3

end OMA.R_oeis_a217500_R2_H1_R1_H2_R1
