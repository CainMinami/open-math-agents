import OMAReductions.R_mse_1065941_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of mse-1065941.R1.H2.R1 at n = 340 checked case by case. -/

namespace OMA.R_mse_1065941_R1_H2_R1_H2_R1


private theorem block_301 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) :
    Odd n → 1 < n → Squarefree n → ¬ 3 ∣ n → n.totient ∣ n - 1 → n.Prime := by
  interval_cases n
  · intro h0 h1 h2 h3 h4; exact absurd h4 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h3 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h4 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h3 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h2 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h4 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h3 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h4 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h2 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))

private theorem block_326 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 340) :
    Odd n → 1 < n → Squarefree n → ¬ 3 ∣ n → n.totient ∣ n - 1 → n.Prime := by
  interval_cases n
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h3 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h4 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h2 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h4 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h3 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 340 → Odd n → 1 < n → Squarefree n → ¬ 3 ∣ n → n.totient ∣ n - 1 → n.Prime

def H2 : Prop := ∀ n : ℕ, 340 < n → Odd n → 1 < n → Squarefree n → ¬ 3 ∣ n → n.totient ∣ n - 1 → n.Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 326 with g325 | g325
  · exact block_301 n (by omega) (by omega) h0 h1 h2 h3 h4
  exact block_326 n (by omega) (by omega) h0 h1 h2 h3 h4

theorem main : H1 → H2 → OMA.R_mse_1065941_R1_H2_R1.H2 := by
  intro hA hB n hlo h0 h1 h2 h3 h4
  by_cases hle : n ≤ 340
  · exact hA n (by omega) hle h0 h1 h2 h3 h4
  · exact hB n (by omega) h0 h1 h2 h3 h4

end OMA.R_mse_1065941_R1_H2_R1_H2_R1
