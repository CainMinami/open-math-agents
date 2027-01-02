import OMAReductions.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a155860.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1400 with explicit witnesses. -/

namespace OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


private theorem block_1251 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_1276 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_1301 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_1326 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 6, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_1351 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_1376 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 2, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, 1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

def H1 : Prop := ∀ n : ℕ, 1250 < n → n ≤ 1400 → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop := ∀ n : ℕ, 1400 < n → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  rcases Nat.lt_or_ge n 1276 with g1275 | g1275
  · exact block_1251 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1301 with g1300 | g1300
  · exact block_1276 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1326 with g1325 | g1325
  · exact block_1301 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1351 with g1350 | g1350
  · exact block_1326 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1376 with g1375 | g1375
  · exact block_1351 n (by omega) (by omega)
  exact block_1376 n (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 1400
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
