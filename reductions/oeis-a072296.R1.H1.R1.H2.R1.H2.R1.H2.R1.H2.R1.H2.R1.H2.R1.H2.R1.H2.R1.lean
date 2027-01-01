import OMAReductions.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a072296.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1410 with explicit witnesses. -/

namespace OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


private theorem block_1261 (m : ℕ) (hlo : 1261 ≤ m) (hhi : m ≤ 1285) :
    (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨19, 1249, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨11, 1259, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨37, 1237, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨17, 1259, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1286 (m : ℕ) (hlo : 1286 ≤ m) (hhi : m ≤ 1310) :
    (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · intro h0 h1 h2 h3 h4; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h2 (by first | (norm_num; done) | decide +kernel)

private theorem block_1311 (m : ℕ) (hlo : 1311 ≤ m) (hhi : m ≤ 1335) :
    (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨13, 1303, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1336 (m : ℕ) (hlo : 1336 ≤ m) (hhi : m ≤ 1360) :
    (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · intro h0 h1 h2 h3 h4; exact ⟨17, 1319, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨13, 1327, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨23, 1319, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨29, 1319, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨31, 1321, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨31, 1327, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨41, 1319, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_1361 (m : ℕ) (hlo : 1361 ≤ m) (hhi : m ≤ 1385) :
    (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1386 (m : ℕ) (hlo : 1386 ≤ m) (hhi : m ≤ 1410) :
    (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨17, 1373, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨13, 1381, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨23, 1373, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨19, 1381, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact ⟨41, 1367, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ m : ℕ, 1260 < m → m ≤ 1410 → (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

def H2 : Prop := ∀ m : ℕ, 1410 < m → (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 1286 with g1285 | g1285
  · exact block_1261 m (by omega) (by omega) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 1311 with g1310 | g1310
  · exact block_1286 m (by omega) (by omega) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 1336 with g1335 | g1335
  · exact block_1311 m (by omega) (by omega) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 1361 with g1360 | g1360
  · exact block_1336 m (by omega) (by omega) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 1386 with g1385 | g1385
  · exact block_1361 m (by omega) (by omega) h0 h1 h2 h3 h4
  exact block_1386 m (by omega) (by omega) h0 h1 h2 h3 h4

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB m hlo h0 h1 h2 h3 h4
  by_cases hle : m ≤ 1410
  · exact hA m (by omega) hle h0 h1 h2 h3 h4
  · exact hB m (by omega) h0 h1 h2 h3 h4

end OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
