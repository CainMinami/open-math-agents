import OMAReductions.R_mse_214319_R1
import Mathlib

/-! Threshold split of H1 of mse-214319.R1 at n = 42 checked case by case. -/

namespace OMA.R_mse_214319_R1_H1_R1


private theorem block_3 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 27) :
    Even n → 2 ^ n ≤ 7 ^ n % 4 ^ n := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))

private theorem block_28 (n : ℕ) (hlo : 28 ≤ n) (hhi : n ≤ 42) :
    Even n → 2 ^ n ≤ 7 ^ n % 4 ^ n := by
  interval_cases n
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)

def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 42 → Even n → 2 ^ n ≤ 7 ^ n % 4 ^ n

def H2 : Prop := ∀ n : ℕ, 42 < n → Even n → 2 ^ n ≤ 7 ^ n % 4 ^ n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  rcases Nat.lt_or_ge n 28 with g27 | g27
  · exact block_3 n (by omega) (by omega) h0
  exact block_28 n (by omega) (by omega) h0

theorem main : H1 → H2 → OMA.R_mse_214319_R1.H1 := by
  intro hA hB n hlo h0
  by_cases hle : n ≤ 42
  · exact hA n (by omega) hle h0
  · exact hB n (by omega) h0

end OMA.R_mse_214319_R1_H1_R1
