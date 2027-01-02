import OMAReductions.R_oeis_a217495_R2_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a217495.R2.H2.R1 at n = 140; each Mersenne number in range has an explicit divisor. -/

namespace OMA.R_oeis_a217495_R2_H2_R1_H2_R1

open OMA.S_oeis_a217495

private theorem comp (p d : ℕ) (hd : 1 < d) (h : 2 ^ p % d = 1) (hlt : d < 2 ^ p - 1) : ¬ (2 ^ p - 1).Prime := by
  intro hp
  have hdvd : d ∣ 2 ^ p - 1 := by
    have e := Nat.div_add_mod (2 ^ p) d
    rw [h] at e
    exact ⟨2 ^ p / d, by omega⟩
  rcases (Nat.dvd_prime hp).1 hdvd with r | r <;> omega

def H1 : Prop := ∀ n : ℕ, 100 < n → n ≤ 140 → n % 3 = 2 → Odd n → (f n).Prime → ¬ (2 ^ f n - 1).Prime

def H2 : Prop := ∀ n : ℕ, 140 < n → n % 3 = 2 → Odd n → (f n).Prime → ¬ (2 ^ f n - 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  interval_cases n
  · exact absurd h2 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h2 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact comp _ 46443071 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h2 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact comp _ 592337 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h2 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h2 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h0 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a217495_R2_H2_R1.H2 := by
  intro hA hB n hlo h0 h1 h2
  by_cases hle : n ≤ 140
  · exact hA n (by omega) hle h0 h1 h2
  · exact hB n (by omega) h0 h1 h2

end OMA.R_oeis_a217495_R2_H2_R1_H2_R1
