import OMAReductions.R_oeis_a001101_R1_H4_R1

-- Step oeis-a001101.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a001101.R1.H4.R1
-- Credit: @sonyafarmer54-art
-- H1 := (∃ k N : ℕ, 1 ≤ k ∧ ∀ x : ℕ, N ≤ x → x ≤ k * Nat.count IsMoran x * (Nat.log 2 x) ^ 2) → (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c ≤ (Nat.count IsMoran x : ℝ) * Real.log x ^ 2 / x)
theorem OMA.a001101_bridge (cnt : ℕ → ℕ)
    (h : ∃ k N : ℕ, 1 ≤ k ∧ ∀ x : ℕ, N ≤ x → x ≤ k * cnt x * (Nat.log 2 x) ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in Filter.atTop, c ≤ (cnt x : ℝ) * Real.log x ^ 2 / x := by
  obtain ⟨k, N, hk, h⟩ := h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨Real.log 2 ^ 2 / k, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with x hx
  have h1 : (x : ℝ) ≤ k * cnt x * (Nat.log 2 x : ℝ) ^ 2 := by exact_mod_cast h x (by omega)
  have hl := Real.log_le_log (by positivity) (show (2 : ℝ) ^ Nat.log 2 x ≤ x by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  rw [Real.log_pow] at hl
  rw [div_le_div_iff₀ hk' (by exact_mod_cast (by omega : 0 < x))]
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2)
    (by positivity : (0 : ℝ) ≤ k * cnt x)
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (Real.log 2))]

theorem OMA.solution : OMA.R_oeis_a001101_R1_H4_R1.H1 := fun h =>
  OMA.a001101_bridge _ h
