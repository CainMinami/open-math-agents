import OMAStatements.S_arxiv_1804_05047_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05047_c2.main := by
  intro N d hd hN
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hNd : ((d : ℝ) + 1) < N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have hpos1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hpos hpos1]
    nlinarith
  · rw [div_lt_one hpos]
    nlinarith
  · intro x C hX hY vol hx hY0 hcopy hbound hvol
    have hx0 : 0 < x := by linarith
    have hexp : vol ^ ((N * d : ℝ) / ((N : ℝ) ^ 2 - 1)) = x ^ (N * d) := by
      have h1 : ((N ^ 2 - 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
        push_cast; ring
      rw [hvol, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, h1,
        mul_div_cancel₀ _ hpos.ne', ← Real.rpow_natCast]
      push_cast; ring_nf
    rw [hexp]
    have : x * hY ≤ x * (C * x ^ (N * d)) := by
      calc x * hY ≤ hX := hcopy
        _ ≤ C * x ^ (N * d + 1) := hbound
        _ = x * (C * x ^ (N * d)) := by ring
    exact le_of_mul_le_mul_left this hx0
