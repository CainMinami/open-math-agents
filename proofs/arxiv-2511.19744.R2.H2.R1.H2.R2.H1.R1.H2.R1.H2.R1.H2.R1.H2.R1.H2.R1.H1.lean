import OMAReductions.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step arxiv-2511.19744.R2.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Reduction by @chaselario. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- The upper bound 9033467 is itself generated: 9033466 = 2 * 13 * 157 * 2213, and
-- 13, 157, 2213 are generated from 3, 7, 79 (156 = 4 * 3 * 13, 2212 = 4 * 7 * 79,
-- 78 = 2 * 3 * 13, 6 = 2 * 3, 12 = 4 * 3, 2 divides 4).

theorem OMA.solution : OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro B _ hB
  refine ⟨9033467, hB, ?_⟩
  intro S hS
  have h3 : (3 : ℕ) ∈ S := hS 3 (by norm_num) (by decide) (by norm_num) ∅ (by simp) (by decide)
  have h7 : (7 : ℕ) ∈ S := hS 7 (by norm_num) (by decide) (by norm_num) {3}
    (by simpa using h3) (by decide)
  have h13 : (13 : ℕ) ∈ S := hS 13 (by norm_num) (by decide) (by norm_num) {3}
    (by simpa using h3) (by decide)
  have h79 : (79 : ℕ) ∈ S := hS 79 (by norm_num) (by decide) (by norm_num) {3, 13}
    (by simp [h3, h13]) (by decide)
  have h157 : (157 : ℕ) ∈ S := hS 157 (by norm_num) (by decide) (by norm_num) {3, 13}
    (by simp [h3, h13]) (by decide)
  have h2213 : (2213 : ℕ) ∈ S := hS 2213 (by norm_num) (by decide) (by norm_num) {7, 79}
    (by simp [h7, h79]) (by decide)
  exact hS 9033467 (by norm_num) (by decide) (by norm_num) {13, 157, 2213}
    (by simp [h13, h157, h2213]) (by decide)
