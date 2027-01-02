import OMAStatements.S_mse_3131506_c2

open OMA.S_mse_3131506_c2

private theorem criterion (p q : ℕ) (h : Consecutive p q) :
    Real.sqrt q - Real.sqrt p < 1 ↔ (q - p - 1)^2 < 4*p := by
  have hpq := h.2.2.1
  have he : (↑(q - p - 1) : ℝ) = (q : ℝ) - p - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q - p), Nat.cast_sub hpq.le, Nat.cast_one]
  have ha := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have hb := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  have hs := Real.sqrt_nonneg (p : ℝ)
  have ht := Real.sqrt_nonneg (q : ℝ)
  have hx : 0 ≤ (q : ℝ) - p - 1 := he ▸ Nat.cast_nonneg _
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow, he, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ↔ Real.sqrt q ^ 2 < (Real.sqrt p + 1)^2 := by
      rw [sq_lt_sq₀ ht (by positivity)]
      constructor <;> intro h' <;> linarith
    _ ↔ (q : ℝ) - p - 1 < 2 * Real.sqrt p := by
      constructor <;> intro h' <;> nlinarith
    _ ↔ _ := by
      rw [← sq_lt_sq₀ hx (by positivity)]
      constructor <;> intro h' <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_mse_3131506_c2.main := by
  constructor
  · exact ⟨fun H p q h => (criterion p q h).mp (H p q h),
           fun H p q h => (criterion p q h).mpr (H p q h)⟩
  constructor
  · intro H ε hε
    obtain ⟨N, hN⟩ := H (min 1 (ε / 3)) (by positivity)
    refine ⟨N, fun p q hn h => ?_⟩
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (lt_of_le_of_lt (le_abs_self _) (hN p q hn h))
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast h.1.one_lt.le
    have hs : 1 ≤ Real.sqrt p := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p), Real.sqrt_nonneg (p : ℝ)]
    have hm := mul_lt_mul_of_pos_right h₂
      (show 0 < Real.sqrt q + Real.sqrt p by linarith [Real.sqrt_nonneg (q : ℝ)])
    have hk := mul_lt_mul_of_pos_left
      (show Real.sqrt q + Real.sqrt p < 3 * Real.sqrt p by linarith) hε
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)]
  · intro H ε hε
    obtain ⟨N, hN⟩ := H ε hε
    refine ⟨N, fun p q hn h => ?_⟩
    have hp : (0 : ℝ) < p := by exact_mod_cast h.1.pos
    have hl := Real.sqrt_le_sqrt (show (p : ℝ) ≤ q by exact_mod_cast h.2.2.1.le)
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    apply lt_of_mul_lt_mul_right _ (Real.sqrt_nonneg (p : ℝ))
    nlinarith [hN p q hn h, Real.sq_sqrt hp.le,
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q),
      mul_nonneg (sub_nonneg.mpr hl) (Real.sqrt_nonneg (q : ℝ))]
