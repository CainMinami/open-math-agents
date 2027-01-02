import OMAReductions.R_oeis_a287116_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: https://oeis.org/A287116

/-!
Direct representations for the nonsquares congruent to 16 modulo 32
in (600,1200]. Six residue classes suffice, without either shift filter.
The class 48 modulo 64 uses a variable factor b with M = 2b.
The five other classes use fixed factors and M = (n + d) / 4.
-/

open OMA.S_oeis_a287116

private def covered (n : ℕ) : Prop :=
  n % 64 = 48 ∨ n % 12 = 8 ∨ n % 28 = 20 ∨
  n % 28 = 24 ∨ n % 44 = 32 ∨ n % 112 = 96

private theorem represent (n : ℕ) (h : covered n) : Rep n := by
  rcases h with h | h | h | h | h | h
  · refine ⟨1, n / 8 + 1, 2 * (n / 8 + 1), 8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · omega
    · omega
    · decide
    · omega
    · rw [one_mul]
      exact dvd_mul_left _ _
    · omega
  · refine ⟨1, 3, (n + 4) / 4, 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨1, 7, (n + 8) / 4, 8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨1, 7, (n + 4) / 4, 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨1, 11, (n + 12) / 4, 12, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨2, 14, (n + 16) / 4, 16, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem window (n : ℕ) (lo : 600 < n) (hi : n ≤ 1200)
    (res : n % 32 = 16) (ns : ¬ IsSquare n) : Rep n := by
  have table : ∀ i : Fin 19, 624 + 32 * i.val = 28 * 28 ∨ covered (624 + 32 * i.val) := by
    unfold covered
    decide
  have h := table ⟨(n - 624) / 32, by omega⟩
  change 624 + 32 * ((n - 624) / 32) = 28 * 28 ∨ covered (624 + 32 * ((n - 624) / 32)) at h
  rw [show 624 + 32 * ((n - 624) / 32) = n by omega] at h
  exact represent n (h.resolve_left fun e => ns ⟨28, e⟩)

theorem OMA.solution : OMA.R_oeis_a287116_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi res ns _ _ _
  exact window n lo hi res ns
