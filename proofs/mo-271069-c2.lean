import OMAStatements.S_mo_271069_c2
import Mathlib

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_271069_c2.main := by
  intro d C hC
  dsimp only
  have hrhs : (1 + X : ℤ⟦X⟧) ^ 5 =
      1 + PowerSeries.C 5 * X + PowerSeries.C 10 * X ^ 2 + PowerSeries.C 10 * X ^ 3 +
        PowerSeries.C 5 * X ^ 4 + X ^ 5 := by
    simp only [map_ofNat]
    ring
  rw [hrhs] at hC
  have h0 := congrArg (coeff 0) hC
  have h1 := congrArg (coeff (0 + 1)) hC
  have h2 := congrArg (coeff (1 + 1)) hC
  have h3 := congrArg (coeff (2 + 1)) hC
  simp only [mul_add, mul_one, ← mul_assoc, coeff_succ_mul_X, coeff_zero_mul_X,
    coeff_one, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, map_add, coeff_mul_C] at h0 h1 h2 h3
  have hc0 : coeff 0 C = 1 := by simpa using h0
  have hc1 : coeff 1 C = 5 - d := by
    have h1' : coeff 1 C + coeff 0 C * d = 5 := by
      simpa [mul_comm] using h1
    rw [hc0, one_mul] at h1'
    linarith
  have hc2 : coeff 2 C = d ^ 2 - 5 * d + 10 := by
    have h2' : coeff 2 C + coeff 1 C * d = 10 := by
      simpa [mul_comm] using h2
    rw [hc1] at h2'
    linarith
  have hc3 : coeff 3 C = -d ^ 3 + 5 * d ^ 2 - 10 * d + 10 := by
    have h3' : coeff 3 C + coeff 2 C * d = 10 := by
      simpa [mul_comm] using h3
    rw [hc2] at h3'
    linarith
  have hb3 : 4 - d * coeff 3 C = d ^ 4 - 5 * d ^ 3 + 10 * d ^ 2 - 10 * d + 4 := by
    rw [hc3]; ring
  have heven : (2 : ℤ) ∣ 4 - d * coeff 3 C := by
    rw [hb3]
    rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨8 * k ^ 4 - 20 * k ^ 3 + 20 * k ^ 2 - 10 * k + 2, by ring⟩
    · exact ⟨8 * k ^ 4 - 4 * k ^ 3 + 2 * k ^ 2 - k, by ring⟩
  have hp1 : d * (coeff 1 C ^ 2 - 2 * coeff 2 C) = d * (5 - d ^ 2) := by
    rw [hc1, hc2]; ring
  exact ⟨⟨hc1, hc2, hc3⟩, hb3, heven, hp1⟩
