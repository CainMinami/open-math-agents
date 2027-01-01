import OMAStatements.S_mo_117005_c2

theorem OMA.solution : type_of% @OMA.S_mo_117005_c2.main := by
  intro a p hp B
  let z : ℤ := a + 1 + 2 * (|a| + B + 4)
  have hz : z ≥ a + 2 * (B : ℤ) + 9 ∧ z ≥ 2 * (B : ℤ) + 9 := by
    unfold z
    have := neg_le_abs a
    have := abs_nonneg a
    omega
  have hpow : z ≤ z ^ p := by
    simpa using (pow_le_pow_right₀ (show 1 ≤ z by omega) (show 1 ≤ p by omega))
  have hpar : z ^ p ≡ z [ZMOD 2] := by
    have h : z ≡ 0 [ZMOD 2] ∨ z ≡ 1 [ZMOD 2] := by
      unfold Int.ModEq
      omega
    rcases h with h | h
    · exact (h.pow p).trans (by rw [zero_pow (show p ≠ 0 by omega)]; exact h.symm)
    · exact (h.pow p).trans (by rw [one_pow]; exact h.symm)
  have he : z ^ p % 2 = (a + 1) % 2 := by
    change z ^ p % 2 = z % 2 at hpar
    rw [hpar]
    unfold z
    omega
  let x := (z ^ p - a - 1) / 2
  have hx : 2 * x = z ^ p - a - 1 := by unfold x; omega
  refine ⟨x, x + 1, z, by omega, by omega, by omega, ?_⟩
  linarith only [hx]
