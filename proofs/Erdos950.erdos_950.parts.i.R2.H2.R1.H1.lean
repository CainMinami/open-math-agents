import OMAReductions.R_Erdos950_erdos_950_parts_i_R2_H2_R1

-- Step Erdos950.erdos_950.parts.i.R2.H2.R1.H1: hypothesis H1 of reduction Erdos950.erdos_950.parts.i.R2.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,     log (Nat.nth Nat.Prime N) ≤ (1+δ) * log N ∧     (Nat.nth Nat.Prime N : ℝ) ≤ 16 * N * log N

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_i_R2_H2_R1.H1 :=
  OMA.R_Erdos950_erdos_950_parts_i_R2_H2_R1.elementary_envelope

