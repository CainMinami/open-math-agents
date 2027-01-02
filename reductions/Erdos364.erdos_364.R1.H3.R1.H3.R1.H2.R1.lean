import OMAReductions.R_Erdos364_erdos_364_R1_H3_R1_H3_R1
import Mathlib

/-! Threshold split of H2 of Erdos364.erdos_364.R1.H3.R1.H3.R1 at n = 340 checked case by case. -/

namespace OMA.R_Erdos364_erdos_364_R1_H3_R1_H3_R1_H2_R1


private theorem block_301 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) :
    n % 36 = 35 → 36 ∣ n + 1 → 4 ∣ n + 1 → ¬ (Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧ Nat.Powerful (n + 2)) := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))

private theorem block_326 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 340) :
    n % 36 = 35 → 36 ∣ n + 1 → 4 ∣ n + 1 → ¬ (Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧ Nat.Powerful (n + 2)) := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel | (norm_num [Nat.ModEq]; done))

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 340 → n % 36 = 35 → 36 ∣ n + 1 → 4 ∣ n + 1 → ¬ (Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧ Nat.Powerful (n + 2))

def H2 : Prop := ∀ n : ℕ, 340 < n → n % 36 = 35 → 36 ∣ n + 1 → 4 ∣ n + 1 → ¬ (Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧ Nat.Powerful (n + 2))

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  rcases Nat.lt_or_ge n 326 with g325 | g325
  · exact block_301 n (by omega) (by omega) h0 h1 h2
  exact block_326 n (by omega) (by omega) h0 h1 h2

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_R1_H3_R1_H3_R1.H2 := by
  intro hA hB n hlo h0 h1 h2
  by_cases hle : n ≤ 340
  · exact hA n (by omega) hle h0 h1 h2
  · exact hB n (by omega) h0 h1 h2

end OMA.R_Erdos364_erdos_364_R1_H3_R1_H3_R1_H2_R1
