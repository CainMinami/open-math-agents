import OMAReductions.R_oeis_a217621_R2_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a217621.R2.H2.R1 at n = 332; each Mersenne number in range has an explicit divisor. -/

namespace OMA.R_oeis_a217621_R2_H2_R1_H2_R1

open OMA.S_oeis_a217621

private theorem comp (p d : ℕ) (hd : 1 < d) (h : 2 ^ p % d = 1) (hlt : d < 2 ^ p - 1) : ¬ (2 ^ p - 1).Prime := by
  intro hp
  have hdvd : d ∣ 2 ^ p - 1 := by
    have e := Nat.div_add_mod (2 ^ p) d
    rw [h] at e
    exact ⟨2 ^ p / d, by omega⟩
  rcases (Nat.dvd_prime hp).1 hdvd with r | r <;> omega

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 332 → n % 3 = 0 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

def H2 : Prop := ∀ n : ℕ, 332 < n → n % 3 = 0 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  interval_cases n
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact comp _ 51974268161 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a217621_R2_H2_R1.H2 := by
  intro hA hB n hlo h0 h1
  by_cases hle : n ≤ 332
  · exact hA n (by omega) hle h0 h1
  · exact hB n (by omega) h0 h1

end OMA.R_oeis_a217621_R2_H2_R1_H2_R1
