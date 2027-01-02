import OMAReductions.R_arxiv_2608_24930_R1_H2_R1

-- Step arxiv-2608.24930.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2608.24930.R1.H2.R1
-- Credit: @yidakra
-- H1 := ∀ C : ℝ, C ≤ 0 → 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,     4 * C - ε ≤ (∑ q ∈ (Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter Nat.Prime,       ∑ _p ∈ (Finset.range (q + 1)).filter (fun p : ℕ =>         p.Prime ∧ ⌈x⌉₊ ≤ p * q ∧ p * q ≤ ⌊upperEndpoint C x⌋₊), (1 : ℝ) / q)

theorem OMA.solution : OMA.R_arxiv_2608_24930_R1_H2_R1.H1 := by
  intro C h1 h2
  exfalso
  linarith
