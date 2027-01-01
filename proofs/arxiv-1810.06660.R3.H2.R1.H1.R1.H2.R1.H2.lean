import OMAReductions.R_arxiv_1810_06660_R3_H2_R1_H1_R1_H2_R1

-- Step arxiv-1810.06660.R3.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction arxiv-1810.06660.R3.H2.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H2 := ∀ n k ℓ μ d f g : ℕ, 300 < n → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],     G.IsSRGWith n k ℓ μ →     Gᶜ.IsSRGWith n (n - k - 1) (n + μ - 2 * k - 2) (n + ℓ - 2 * k) →     100 < n → 18 < k → 18 < n - k - 1 → n ≤ 2 * k → ℓ + 2 ≤ k → 1 ≤ μ → μ < k →     0 < d → ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ) = (d : ℤ) ^ 2 →     f + g = n - 1 →     2 * (k : ℤ) + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ) + ((f : ℤ) - g) * (d : ℤ) = 0 →     G.Connected → Even n → G.lineGraph.Colorable k

theorem OMA.solution : OMA.R_arxiv_1810_06660_R3_H2_R1_H1_R1_H2_R1.H2 := by
  intro n _ _ _ _ _ _ hgt hle
  exact (Nat.not_lt_of_ge hle hgt).elim
