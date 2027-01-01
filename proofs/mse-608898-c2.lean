import OMAStatements.S_mse_608898_c2
import Mathlib

namespace P608898

theorem levels (H : ℤ) (hH : 4 ≤ H) (j : ℤ) :
    (∃ t : ℚ, 0 < t ∧ t < 2 * (H - 1) ∧ 1 + (H - 1) * t = H * j) ↔ 1 ≤ j ∧ j ≤ 2 * H - 4 := by
  have hH' : (4 : ℚ) ≤ H := by exact_mod_cast hH
  constructor
  · rintro ⟨t, ht0, ht1, he⟩
    have h1 : (1 : ℚ) < H * j := by nlinarith
    have h2 : (H : ℚ) * j < 1 + 2 * (H - 1) ^ 2 := by nlinarith
    have h1' : 1 < H * j := by exact_mod_cast h1
    have h2' : H * j < 1 + 2 * (H - 1) ^ 2 := by exact_mod_cast h2
    constructor
    · by_contra h
      push Not at h
      nlinarith
    · by_contra h
      push Not at h
      nlinarith
  · rintro ⟨hj1, hj2⟩
    have hj1' : (1 : ℚ) ≤ j := by exact_mod_cast hj1
    have hj2' : (j : ℚ) ≤ 2 * H - 4 := by exact_mod_cast hj2
    have hpos : (0 : ℚ) < H - 1 := by linarith
    refine ⟨(H * j - 1) / (H - 1), ?_, ?_, ?_⟩
    · apply div_pos _ hpos
      nlinarith
    · rw [div_lt_iff₀ hpos]
      nlinarith
    · field_simp
      ring

theorem nodvd1 (H : ℤ) (hH : 4 ≤ H) : ¬ H ∣ 1 + (H - 1) * (H - 1) := by
  intro h
  have e : 1 + (H - 1) * (H - 1) = H * (H - 2) + 2 := by ring
  rw [e] at h
  have h2 : H ∣ 2 := (Int.dvd_add_right (dvd_mul_right H (H - 2))).mp h
  have := Int.le_of_dvd (by norm_num) h2
  omega

theorem nodvd2 (H : ℤ) (hH : 4 ≤ H) : ¬ H ∣ 1 + (H - 1) * (2 * (H - 1)) := by
  intro h
  have e : 1 + (H - 1) * (2 * (H - 1)) = H * (2 * H - 4) + 3 := by ring
  rw [e] at h
  have h3 : H ∣ 3 := (Int.dvd_add_right (dvd_mul_right H (2 * H - 4))).mp h
  have := Int.le_of_dvd (by norm_num) h3
  omega

theorem card_eq (H : ℤ) (hH : 4 ≤ H) : ((Finset.Icc (1 : ℤ) (2 * H - 4)).card + 1 : ℤ) = 2 * H - 3 := by
  rw [Int.card_Icc]
  omega

end P608898

theorem OMA.solution : type_of% @OMA.S_mse_608898_c2.main := fun H hH =>
  ⟨P608898.levels H hH, P608898.nodvd1 H hH, P608898.nodvd2 H hH, P608898.card_eq H hH⟩
