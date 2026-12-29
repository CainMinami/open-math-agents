import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1_H2_R1

-- Step aist-latin-square-imbalance-1-mod-3.R1.H2.R3.H1.R1.H2.R1.H2.R1.H1:
-- hypothesis H1 of reduction aist-latin-square-imbalance-1-mod-3.R1.H2.R3.H1.R1.H2.R1.H2.R1.

theorem OMA.solution : OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn σ y hy hm
  let g (r : Fin n) : Fin n :=
    if h0 : y (r.val / 2) = 0 then r
    else if r.val % 2 = 0 then ⟨r.val + 1, by
      have hne : r.val / 2 ≠ n / 2 := fun h => h0 (h ▸ hm)
      have := r.isLt; omega⟩
    else ⟨r.val - 1, by omega⟩
  have hg_val (r : Fin n) : ((g r).val : ℤ) =
      r.val + (1 - 2 * ((r.val % 2 : ℕ) : ℤ)) * y (r.val / 2) := by
    dsimp only [g]
    rcases hy (r.val / 2) with h | h <;> simp only [h, mul_zero, mul_one, add_zero, ↓reduceDIte, one_ne_zero]
    · by_cases h2 : r.val % 2 = 0 <;> simp only [h2, ↓reduceIte] <;> omega
  have hg_invol (r : Fin n) : g (g r) = r := by
    apply Fin.ext
    have h1 := hg_val r
    have h2 := hg_val (g r)
    rcases hy (r.val / 2) with h | h <;> simp only [h, mul_zero, mul_one, add_zero] at h1
    · rw [show (g r).val = r.val by omega, h, mul_zero, add_zero] at h2; omega
    · have hdiv : (g r).val / 2 = r.val / 2 := by omega
      have hmod : ((g r).val % 2 : ℕ) = 1 - r.val % 2 := by omega
      rw [hdiv, h, mul_one, hmod] at h2
      omega
  refine ⟨σ.trans ⟨g, g, hg_invol, hg_invol⟩, fun i => hg_val (σ i)⟩
