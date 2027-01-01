import OMAReductions.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of OeisA219023.conjecture_2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 5650 with explicit witnesses. -/

namespace OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


private theorem block_5501 (n : ℕ) (hlo : 5501 ≤ n) (hhi : n ≤ 5525) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact ⟨5651, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6607, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6133, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5519, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5659, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5869, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5879, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5743, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5581, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5669, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5693, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6337, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5741, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5521, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5923, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6053, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5647, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6163, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5897, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5897, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6703, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6257, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5801, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5851, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5741, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩

private theorem block_5526 (n : ℕ) (hlo : 5526 ≤ n) (hhi : n ≤ 5550) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact ⟨5659, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5857, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5801, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5531, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6691, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6653, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6199, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5581, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5639, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5779, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5641, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨7079, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6143, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5779, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5693, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5569, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6079, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5573, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5849, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6079, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5849, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5987, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6133, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6857, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5807, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩

private theorem block_5551 (n : ℕ) (hlo : 5551 ≤ n) (hhi : n ≤ 5575) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact ⟨5851, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5717, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5881, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5557, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5657, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6121, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨7459, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6983, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5801, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5581, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6113, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5867, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5743, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6047, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5623, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5689, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6947, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6131, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6091, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6089, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5791, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨7207, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6761, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5651, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5743, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩

private theorem block_5576 (n : ℕ) (hlo : 5576 ≤ n) (hhi : n ≤ 5600) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact ⟨6473, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6229, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6553, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5867, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5737, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5821, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5939, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5923, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5779, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5783, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5651, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5659, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6521, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5987, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5689, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6263, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6047, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5743, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5807, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6199, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5683, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5939, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6011, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5659, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6101, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩

private theorem block_5601 (n : ℕ) (hlo : 5601 ≤ n) (hhi : n ≤ 5625) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact ⟨6361, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5749, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨7121, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5647, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6271, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5903, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5659, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5683, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5657, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5641, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5839, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨7109, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5651, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6007, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5669, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5659, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6709, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5813, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5647, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5659, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5651, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5839, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5791, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5861, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5659, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩

private theorem block_5626 (n : ℕ) (hlo : 5626 ≤ n) (hhi : n ≤ 5650) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact ⟨6361, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6089, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5651, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6451, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6269, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5849, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨7507, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6983, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5779, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5701, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5813, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6007, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6703, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6581, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5927, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6163, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨6047, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5741, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5659, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5669, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5653, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨8419, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5741, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5939, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5881, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩

def H1 : Prop := ∀ n : ℕ, 5500 < n → n ≤ 5650 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p)

def H2 : Prop := ∀ n : ℕ, 5650 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p)

theorem H1_holds : H1 := by
  intro n hlo hhi
  rcases Nat.lt_or_ge n 5526 with g5525 | g5525
  · exact block_5501 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5551 with g5550 | g5550
  · exact block_5526 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5576 with g5575 | g5575
  · exact block_5551 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5601 with g5600 | g5600
  · exact block_5576 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5626 with g5625 | g5625
  · exact block_5601 n (by omega) (by omega)
  exact block_5626 n (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 5650
  · exact h1 n (by omega) hle
  · exact h2 n (by omega)

end OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
