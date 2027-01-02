import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H1_R1
import Mathlib
-- Step OeisA234809.conjecture.R1.H2.R2.H1.R1.H3: hypothesis H3 of reduction OeisA234809.conjecture.R1.H2.R2.H1.R1
-- H3 := ∀ n : ℕ, 16000 < n → n ≤ 22000 → Even n → ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R2_H1_R1.H3 := by
  intro n h1 h2 h3
  have key : ∀ k ∈ List.range 3000, ∃ m ∈ List.range 79, 0 < m ∧ m ^ 2 / 2 ≤ 16002 + 2 * k ∧ (4 * m - 1).Prime ∧
      (16002 + 2 * k - (2 * m - 1)).Coprime (150).factorial := by decide +kernel
  obtain ⟨k, rfl⟩ := h3
  obtain ⟨m, mm, h0, hm, hp, c⟩ := key (k - 8001) (List.mem_range.mpr (by omega))
  rw [show 16002 + 2 * (k - 8001) = k + k by omega] at hm c
  refine ⟨m, h0, hm, ?_, hp⟩
  have := List.mem_range.mp mm
  by_contra h'
  have := (Nat.coprime_factorial_iff (by omega)).1 c
  have := Nat.minFac_sq_le_self (by omega) h'
  nlinarith [show k + k - (2 * m - 1) < 151 ^ 2 by omega]
