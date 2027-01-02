import OMAReductions.R_oeis_a243957_R1_H1_R1
import Mathlib

/-! Threshold split of H1 of oeis-a243957.R1.H1.R1 at n = 8; each Mersenne number in range has an explicit divisor. -/

namespace OMA.R_oeis_a243957_R1_H1_R1_H1_R1

open OMA.S_oeis_a243957

private theorem comp (p d : ℕ) (hd : 1 < d) (h : 2 ^ p % d = 1) (hlt : d < 2 ^ p - 1) : ¬ (2 ^ p - 1).Prime := by
  intro hp
  have hdvd : d ∣ 2 ^ p - 1 := by
    have e := Nat.div_add_mod (2 ^ p) d
    rw [h] at e
    exact ⟨2 ^ p / d, by omega⟩
  rcases (Nat.dvd_prime hp).1 hdvd with r | r <;> omega

def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 8 → n ≤ 301 → (f n).Prime → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

def H2 : Prop := ∀ n : ℕ, 8 < n → n ≤ 301 → (f n).Prime → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  interval_cases n
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact comp _ 20959 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)
  · exact absurd h1 (by first | (norm_num [f]; done) | decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a243957_R1_H1_R1.H1 := by
  intro hA hB n hlo h0 h1 h2
  by_cases hle : n ≤ 8
  · exact hA n (by omega) hle h0 h1 h2
  · exact hB n (by omega) h0 h1 h2

end OMA.R_oeis_a243957_R1_H1_R1_H1_R1
